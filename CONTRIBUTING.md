# Contributing to Horos

Small examples that expose a missing distinction are especially welcome. Include the original question, the allowed premises, the outcome you expected and the outcome you observed. A useful example can be a proof, a counterexample or a search that should have stayed open.

## Reproduce a change

- For the checker and proof records, run `sh test.sh`.
- For search and premise changes, run `sh explore/residual/run.sh`.
- For Lean, follow [the setup instructions](README.md#rebuild-lean-proofs), run the theory checks and replay the bootstrap. For reuse changes, include the transfer controls.

If you already have precompiled dependencies, set `HOROS_PACKAGES` to the absolute path of a compatible Lake packages directory. Do not include local caches, generated binaries or personal paths in commits.

## Review criteria

1. State the exact claim and the assumptions it uses. Changes to binding or replay should include a case that must be rejected.
2. Keep discovery separate from checking. A saved proof must still work without its search procedure. A timeout cannot establish impossibility.
3. Keep the original questions fixed when comparing search methods. Explain any changed question fingerprint and report both gains and regressions. Identify which examples were used during development.

Please include the compiler or Lean version and the commands you ran. Contributions are accepted under the [MIT + No Capture License (MITNC-1.1)](LICENSE).
