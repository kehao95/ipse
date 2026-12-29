# Source from a check script with root set to the repository directory.
# Resolve the pinned toolchain here. Checks then run in fresh directories
# outside the Lake project and cannot rely on elan finding lean-toolchain.
prefix=$(cd "$root" && lean --print-prefix)
PATH="$prefix/bin:$PATH"
export PATH LEAN_ABORT_ON_PANIC=1
case "$(lean --version)" in
    "Lean (version 4.36.0,"*) ;;
    *) echo 'Use Lean v4.36.0 with the matching Mathlib build.' >&2; exit 1 ;;
esac
packages=${IPSE_PACKAGES:-$root/.lake/packages}
if [ ! -d "$packages/mathlib/.lake/build/lib/lean/Mathlib" ]; then
    echo 'Run lake exe cache get at the project root, or set IPSE_PACKAGES to a Lake packages directory with prebuilt Mathlib v4.36.0.' >&2
    exit 1
fi
packages=$(cd "$packages" && pwd -P)
# Only dependency libraries enter the search path. The root project build
# may contain held-out proofs, so never inherit a lake env LEAN_PATH here.
libs=
for dir in "$packages"/*/.lake/build/lib/lean; do
    if [ -d "$dir" ]; then libs="$libs:$dir"; fi
done

# Topological order shared by the clean check and both bootstrap passes.
survey_modules='Discovery Local History Binding Residual Series
Frontier Network Table Greedy Cost Fair Schedule Choices Growth
Projection Observation Capacity Defect Split Relaxation Preparation Withdrawal'
# Shared with the independent executable presentation in l2/check.sh.
code_modules='Coverage Calculus ProofSpace SyntaxCode BindingCode FiniteLayers
Instruction Universal Conditional Signature RuleCode Compilation ClosureCode'
l2_modules="Generation Pullback Generalize Conditions Separation GenerationExamples $code_modules"
theory_modules="$survey_modules $l2_modules"
