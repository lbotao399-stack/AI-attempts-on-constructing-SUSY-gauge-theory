# Independent analytic review of the full joint temporal kernel

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/joint_acceptance_34`.
29 November 2026 UTC. This is a distinct internal AI review, not
external human refereeing or formal verification.

**Decision:** the full two-source convolution and both signed
covariance enclosures are correct on the declared physical domain.
They do not evaluate a physical mixed center or give a sufficiently
small error along the prescribed cutoff family. No original tuning
leaf is completed.

## Frozen material and replay

Input: PR 215, commit
`3734fd7bf60dbc9dc1726117697a5f45b7d5882e`, tree
`5c81c9901a8c01cd089e402efe9a649f49f95eae`.

| Reviewed file | SHA-256 |
|---|---|
| [Kernel proof](../kernel/complete_joint_temporal_kernel.md) | `9b2d7b8a2988156bf31f9d90b9aa96eb7492cd4a31fb1ced1082a24654603067` |
| [Exact verifier](../kernel/verify_joint_temporal_kernel.py) | `36522e766b9457d4685bdf4430fc061d69e010e25621f2fe121df96b17ca10c1` |
| [Author receipt](../kernel/joint_temporal_kernel_checks.json) | `f108f021c527296c347c39075e9f5ef75ec3c382ac6e4e99c727a409f76a55a0` |

I read the proof and complete verifier, independently checked all
six supplier copies against the freshly fetched untruncated input
tree and their local bytes, and replayed the frozen verifier.
All five exact auxiliary method groups passed. Its stdout equals
the author's receipt byte for byte. The independent output is
[kernel_independent_replay.json](kernel_independent_replay.json),
and [kernel_reviewed_bytes.json](kernel_reviewed_bytes.json) records
the frozen source, code, receipt and registry hashes.
The six source checks are provenance checks, and this replay
does not create five further scientific groups.

## Analytic checks

1. In equations (3)--(4), the original integer factors have the same
polar unitary for every odd power because
`M_g K^(1/2)` has positive left factor `T^(1/2)`. Its kernel and
the kernel of its adjoint are trivial, so the polar factor is
unitary on the complete physical space. Padding among the even
widths two, four and eight preserves the parity of each thermal
arc. The same left and right unitary factors therefore transport
all columns together. This is an isometry of the full source
pairings at each fixed parameter. It is not a prescription for
differentiating imaginary powers or freezing those unitary factors.

2. Direct multiplication of the weighted source columns gives the
phase difference `u-s` and precisely the trace ordering of
equation (5). The last imaginary transfer power remains to the
right of the second marked source. Positivity refers to the
real symmetric matrix kernel on the complete underlying real
Hilbert space: every quadratic form is the squared norm of the
same full source combination. Both real and imaginary operator
coordinates and all spinor outputs remain. An off-diagonal entry
is not assigned a sign by that argument.

3. Imaginary transfer powers form a strongly continuous unitary
group on the Hilbert--Schmidt columns. The integrable scalar
density and the product norm bound justify the Bochner integrals
and Fubini interchange in equation (8), without a finite-state
truncation. The general bounded-strip statement uses a weak
integral, as required. At the smallest period the original
width-eight thermal powers are `4,16`; thus the inherited source
bounds and transfer smoothing give the stated domain.

4. I independently verified every coefficient of the rational
partial fractions in equation (9), including its logarithmic
endpoint difference and both arctangent endpoint integrals.
The zero-parameter integral is exactly

\[
\frac1{4\pi}\int_0^\infty
\frac{u\,du}{(u^2+u+1)^2}
=\frac1{4\pi}\left(\frac23-\frac{2\pi}{9\sqrt3}\right)
=\frac1{6\pi}-\frac1{18\sqrt3}.
\]

An independent inverse-Fourier calculation, differentiating the
denominator parameter before its specialization, gives the same
full convolution density:

\[
\frac{s\cosh(\pi s/6)/12-\sinh(\pi s/6)/(6\sqrt3)}
     {\sinh(\pi s/2)}.
\]

Its continuous zero value agrees with the displayed integral.
The original convolution proves positivity and evenness, while
its total mass is exactly `(1/3)(1/3)=1/9`. Its multiplier is
the square of the original reconstruction multiplier. Scalar
positivity alone is not being used to infer positivity of an
arbitrary operator-valued mixed response.

5. The centered inequality in equation (12) follows from the
three-column Gram determinant of the complete source, its
reconstruction, and the other complete source. Expanding the
determinant and dividing by the first positive diagonal entry
gives the displayed square and its two nonnegative covariance
factors. The reconstruction is selfadjoint, so the first
covariance factor uses the exact second moment in equation (10),
not the first moment in its place. The complement inequality
uses the positive scalar multiplier in equation (16); its
center is one third of the actual signed mixed pairing.
Both inequalities are algebraic consequences for full columns,
with no physical state or source restriction.

6. The bounds on the reconstruction multiplier justify equation
(13). They give a variance bound by its first moment and the
constant one-third bound, but no rate tending to zero with `N`.
Noncommutation of the current gives the strict first-moment
inequality (14), not strict variance. The exact full auxiliary
system at transfer `diag(1,1/2)` tensored with all 64 Fock states
has multiplier `4/21` on its whole noncommuting current source.
Thus its first and second moments are `4/21` and `16/441`,
and its filter variance is zero. The same system has

\[
c_1=0,\qquad
c_2(t)=\frac{6[2^{-t}+2^{-(N-t)}]}{N^3(1+2^{-N})},
\]

so its current Wronskian at the stated separated cut is strictly
positive. This is an auxiliary scope check, not a Wilson field
configuration or a physical endpoint value. No division by the
variance occurs in the theorem.

7. The original `gamma_0` commutes with modular conjugation, but
the mixed moment in equation (15) remains independent of the
ordinary current moment. The auxiliary exact fixture explicitly
detects a nonzero factorization residual. The complete physical
determinant consequently requires both moments, as retained in
the physical specialization.

8. Equation (10) concerns two filtered marks in one complete
trace and has multiplier

\[
\frac1{(3+4\sinh^2E)^2}.
\]

A product of separately integrated amplitudes instead has two
independent histories and the multiplier in equation (11).
A common modular variable, or identification of the two transfer
energies, would change the original numerator. The adjacent
physical note retains independent variables and all four
histories in the expanded squared residual.

9. The proof preserves the complete joint source coefficient,
oriented Pfaffian, cubic terms and contacts. The fixed-parameter
Gram is not used to assert positivity of a connected derivative.
Every derivative of a physical rewriting refers to the original
complete mass/gauge response and normalization subtraction.
PR 211 supplies regularity of its declared raw readouts, numerator
and determinant; it does not automatically give coefficient
constants for separate nonlocal modular moments.

## Verification scope and acceptance

The exact auxiliary verifier keeps all six canonical modes, all
64 Fock states, all four coherent spinor outputs, the complete
linear/cubic contact calculation, and both unequal thermal arcs.
Its full source/time fixture has dimension 192 and its independent
zero-variance fixture has dimension 128. Modularly transported
complex coordinates are retained in the complete squared norm.
The analytic full-trace argument, not the finite fixtures,
establishes the theorem for arbitrary admissible complete sources.

The five groups test exact convolution, complete source algebra,
joint source/time normalization and double reconstruction, signed
covariance and mixed spinor moments, and sharpness/zero variance.
They evaluate no SU(2) Wilson physical integral and prove no
cutoff-dependent signed physical estimate.

The kernel theorem is accepted as a new exact reconstruction-aware
enclosure. Its already inherited one-source identity, ordinary
defect Gram and longitudinal tensor identities receive no
additional credit. Actual signed centers and sufficiently small
errors at the same mass and `beta_N=4 log N` remain unproved.
The separate [acceptance decision](fixed_trajectory_acceptance.md)
therefore awards zero new completion credit and retains **40.44**.
