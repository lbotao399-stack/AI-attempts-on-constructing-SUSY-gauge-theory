# Strict isolated exact Q2 predictor geometry leaf

The source ActualFirstExactQ2Core432.lean passed Lean 4.32.0
(8c9756b28d64dab099da31a4c09229a9e6a2ef35, x86_64 Linux release)
with Mathlib revision 81a5d257c8e410db227a6665ed08f64fea08e997,
single-thread direct elaboration and olean emission, exit code 0.
The complete stdout/stderr is replay2.log.

Source pins from original main 4bdfc2e66e84f2767eaf084ee90b821a5eedc810:
- finite Site, Link and advance: ActualFiniteSU2OverlapU01.lean
  blob 387f776c46101b6a23d1dc074ed084261e0468b5;
- signed predecessor paths and physical tangent:
  OriginalActualNativeSignedRootedPredictor851.lean blob
  9ce70a580951ec75d136ac0c014275438c5b0fef and
  ActualFrameFlatSignedPathTangent432.lean blob
  d70c0e95d0ca5875cc18b2a3056994d2fc9e4408;
- exact J-fold physical offset type and formula:
  ActualFirstVariableBox432.lean blob
  5e0d1d1f6de3c955e90b92df9705066b39236924.

The finite geometry and offset definitions are copied in a distinct
namespace (with the cochain color arguments arranged as functions
Fin 3 -> Cochain). The Q2 recursion is the explicit degree-two
ordered BCH law using the physical iPauli bracket, as derived in
the deterministic Q2 packet 6d16dad. The replay proves the exact
signed path sum and BCH concatenation, root lift, injectivity of
the patch lift, J-fold unit weight, and vanishing of its normalized
root Q2. Each listed theorem has only standard Lean axioms:
propext, Classical.choice and Quot.sound or a subset. No sorryAx.

SHA-256 of source:
e2ab664681b685cddce553843a6853388c6a075bb4e4ef64822ea4a8eaefb8ff
SHA-256 of generated .olean (not committed):
c2c1f7d6a6ccf3373ad7949265327ab35102e2d900f06f218b0072c5789e0b76
SHA-256 of replay2.log:
3929a54db9ca351029dfc9eeb7bdbd0c454dbc8114fdab16d226d7dfea96b26f

Reproduce with the same toolchain and cached package revisions,
from an isolated directory with the exact source:
  lean -j1 -o ActualFirstExactQ2Core432.olean ActualFirstExactQ2Core432.lean
with LEAN_PATH including the project's Mathlib and transitive
dependency compiled library directories.

This is not a compiled original native import/adapter. It is a
strict isolated leaf using copied definitions and finite algebra,
not a proof of the actual complete native protected table,
original analytic minimizer, whole stationary force or mixed
component generator. The canonical evaluator and finite
stationarity extension are separate ongoing checks. No score.
