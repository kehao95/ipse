import Bridge
open Lean Meta Elab Tactic

namespace IpseSurvey

private def read (path : String) : IO String := do
  if ← System.FilePath.pathExists path then IO.FS.readFile path else pure "ipse1 network\n"

private def restoreOriginal (key : String) : TacticM Unit := do
  let body ← IO.FS.readFile ("fallback/" ++ key)
  let stx ← IO.ofExcept (Parser.runParserCategory (← getEnv) `term body)
  let bodyTerm : TSyntax `term := ⟨stx⟩
  evalTactic (← `(tactic| exact $bodyTerm:term))

-- Use the same tactic elaboration boundary on replay. Skipping this step
-- changes Lean's hygienic binder identifiers, even when printed goals agree.
elab "ipse_open_slice" : tactic => do
  let some name ← Term.getDeclName? | throwError "not in a theorem"
  IpseBridge.recordOpen (← getMainGoal) name.toString

-- Run the ordinary tactic without hints. No proof is parsed until after failure.
elab "ipse_trial " id:str : tactic => do
  let some name ← Term.getDeclName? | throwError "not in a theorem"
  let key := id.getString
  unless !key.isEmpty && key.toList.all (fun c => c.isAlphanum || c == '-') do
    throwError "invalid row id"
  let some path ← IO.getEnv "IPSE_NET" | throwError "missing network"
  let replay := (← IO.getEnv "IPSE_REPLAY") == some "1"
  let inspectOnly := replay && (← System.FilePath.pathExists ("fallback/" ++ key))
  let before ← read path
  let saved ← saveState
  let err ← try
    withCurrHeartbeats do
      withTheReader Core.Context (fun c => {c with maxHeartbeats := 200000000}) do
        withoutRecover do
          if inspectOnly then
            evalTactic (← `(tactic| ipse_open_slice))
          else
            evalTactic (← `(tactic| ipse_prove))
            unless (← getGoals).isEmpty do throwError "incomplete tree"
    if inspectOnly then
      saved.restore
      pure (some "open")
    else pure none
  catch ex =>
    if ex.isInterrupt then throw ex
    saved.restore
    pure (some (← ex.toMessageData.toString))
  let after ← read path
  unless after.startsWith before do throwError "prefix changed"
  IO.FS.writeFile ("rows/" ++ key) (toJson (name.toString, err)).compress
  if let some reason := err then
    if replay && !inspectOnly then throwError "replay failed at {key}: {reason}"
    unless reason == "open" || reason.startsWith "Ipse search failed: unresolved search " ||
           reason == "Ipse slice budget" || reason.contains "maximum number of heartbeats" do
      throwError "unexpected survey failure at {key}: {reason}"
    if after != before then
      IO.FS.writeFile ("rows/" ++ key ++ ".slice") (after.drop before.length).toString
      if before == "ipse1 network\n" then IO.FS.removeFile path else IO.FS.writeFile path before
    else
      -- A resource stop before native search has no slice. Keep the actual
      -- bound goal as an explicitly unexpanded obligation, without any rule.
      let g ← getMainGoal
      let bound ← g.withContext do
        mkForallFVars ((← getLCtx).getFVarIds.map mkFVar) (← instantiateMVars (← g.getType))
          (usedLetOnly := false) (generalizeNondepLet := false)
      let data ← IO.ofExcept (IpseBridge.Portable.encodeGoal bound)
      let node := Json.arr #[.str "pending", data, .str reason]
      let entry : IpseBridge.Slice := {name := name.toString, nodes := #[node.compress], edges := #[]}
      IO.FS.writeFile ("rows/" ++ key ++ ".slice") entry.text
    restoreOriginal key
  else
    unless after != before do throwError "no proof recorded"

end IpseSurvey
