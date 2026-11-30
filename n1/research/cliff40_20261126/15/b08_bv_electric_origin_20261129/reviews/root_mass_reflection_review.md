# Independent review of the complete mass-reflection calculation

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`. Human operator: Li Botao.
Author reviewed: `/root/signed_acceptance`.
Input: PR #231, `a00e789ab1062eeca85dc33fa8f1c42cccb71fce`.
This is an internal AI analytic review, not external human refereeing
or a proof-kernel verification.

## Decision and independently checked calculation

Accept the exact full-source substitution and its stated endpoint-search
limitation. No actual physical endpoint sign, common-zero exclusion,
determinant margin or admissible residual sequence is established.

I read the proof and verifier and independently checked the original
action and Ward conventions in the pinned sources. The original
chirality identities give `gamma_5^T C=C gamma_5`, anticommutation
with every complete Clifford difference, and commutation with every
Wilson difference. Hence the quadratic form after the determinant-one
change of variables is exactly `C(K-W-m)`. Comparing with the original
law at `-m` requires the full insertion `exp(lambda^T C W lambda)`.
The oriented Berezin Jacobian is one. This is a polynomial identity
on all kernel strata and preserves the thermal seam.

I checked the six readout signs independently from the two original
trace contractions. The full current is even in the Clifford grading,
and the two temporal current matrices are odd. Their transformed
two-source matrices therefore acquire the respective signs minus and
plus before conjugation by the entire `gamma_5`. The two trace
contractions then give `(-,+,+,-,+,-)` in the original order
`c1,c2,s1,s2,tau1,tau2`. The numerator changes sign only after the
insertion is retained on both independent histories; the determinant
keeps its sign under that same inserted comparison.

The original odd variation has `Q_xi lambda=-gamma(F)xi/g`.
The bivector identity `gamma(F)^T C=-C gamma(F)` turns its
transpose in the quadratic insertion into the positive `2/g` linear
contact. Graded differentiation gives

\[
Q_\xi(\lambda^TCW\lambda)
=2(Q_\xi\lambda)^TCW\lambda-\lambda^TC(Q_\xi W)\lambda.
\]

Moving the odd link velocity through the first gluino changes the
second sign to plus. The original endpoint-averaged velocity then
gives exactly the displayed `g/2` cubic contact, including the adjoint
transport at the other endpoint. All forward and backward Wilson
shifts and all seam signs remain. The probe contact vanishes by the
original separation; the Wilson insertion contact does not.

The complete insertion terminates at degree `6N^4`; for each original
two-gluino source its last term vanishes and both independent sums
retain degrees zero through `6N^4-1`. Source-free positivity of its
integral says nothing about the inserted numerator factors. The proof
does not infer opposite signs at the two prescribed mass endpoints.

## Replay and boundaries

I replayed `endpoints/verify_complete_mass_reflection.py` read-only.
Both declared method groups passed, including every source monomial
of its eight-generator algebraic fixture and the separate graded
contact calculation. The fixture checks universal algebra; it is not
an original Wilson gauge integral. A repeated reviewer replay adds
zero primary groups.

The four source copies are bound to their declared original Git blobs
and will also be checked against the immutable PR #231 tree by the
packet gate. The accompanying review JSON binds the exact reviewed
proof, verifier, receipt, provenance and source copies. The author may
use this distinct review in the later packet scope decision, but must
not present the author's own result as independently self-reviewed.

The original normalized quotient, beta trajectory and mass cap remain.
The score is unchanged at `1011/25`; new completion credit is zero.
