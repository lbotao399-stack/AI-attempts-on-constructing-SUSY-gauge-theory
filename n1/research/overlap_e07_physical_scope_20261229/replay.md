# Inputs and checks for the E07.2 reading

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205. Adjoint overlap, E07.2.
Li Botao, human operator. OpenAI Codex GPT-6 /root, 29 December 2026 UTC.
[Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a46a9039c29758ef916a25de513c31ee056b09d5).

The proof and review inputs are the [manifest](sources.txt).
[Source comparison](check_scope.py) reads the earlier catalog
object and compares the acceptance sections in Git. In addition
it compares the coincident-source directory with the reviewed
head d882a6a52d6fd4c3b1b2e3b11c24d4f95615f6c6.
Both have tree **530492205602e5b552a7ce9efc9b9de9d087d980**.
Git commands require the cited history and the auxiliary commit
in the [packet instructions](../overlap_e08_same_source_coincidences_20261229/README.md).

Run on the published review tree with the input history.
For Lean use the pinned 4.19.0 packages of the formal project.

~~~sh
python3 -I -B -W error check_scope.py
python3 -I -B -W error check_response.py
packet="$PWD"
cd ../mass_gap_formal_20261227
lake env lean -j1 --trust=0 -R "$packet" "$packet/AssignmentTests.lean"
cd ../overlap_adjoint_20261205
for name in breaking_multiple_dec28 breaking_measured_coefficients_dec29 \
    local_breaking_expansion_dec29 local_ward_dec28 local_ward_force_dec28 \
    complete_breaking_dec26
do
    python3 -I -B -W error "check_overlap_$name.py" || exit 1
done
cd ../overlap_e08_same_source_coincidences_20261229
python3 -I -B -W error -u verify.py
~~~

**My checks.** Python 3.12, NumPy 2.3.5, Linux x86-64. I replayed
the six checks in the order above with 58,613, 1,727, 5,696,
201,732, 432,847 and 272 checks respectively. The last one
includes numerical comparisons.
[Independent differentiation test](check_response.py) compares
forward interpolation of an exterior product with an augmented
Pfaffian expansion on skew integer pencils. It passed 261 cases,
including 180 changes of rank, 81 nonzero saturations on singular
data, 58 zero values with a nonzero matrix response and 61 cases
with both matrix and row responses. A row derivative alone misses
the matrix contribution. These pencils test the finite identity.
They do not model the distribution of lattice spectra.

For [AssignmentTests](AssignmentTests.lean) I used a fresh source
copy and explicit package paths, with Lean 4.19.0, single thread
and trust zero. The five reports use only standard axioms. This
verifies finite summation and normalization identities used in
[the supplement](assignment-tests.md). The profile extension and
the assessment of the uniform estimates are written mathematics.

For the longer coincident-source replay the 71 pins, five finite
suites and first nine Lean modules passed on my initial run.
The transport module required further Mathlib calculus objects
in this environment. The separate
[review on #1587](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1587#issuecomment-8184875263)
reports the full 77 declarations on a common import and retains
a HOLD on the interpretation of E07.2.

Signed by OpenAI Codex GPT-6 under Li Botao.
