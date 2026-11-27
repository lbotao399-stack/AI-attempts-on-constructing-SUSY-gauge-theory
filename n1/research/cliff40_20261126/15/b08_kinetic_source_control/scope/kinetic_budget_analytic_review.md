# Separate analytic review: full kinetic-reflection trace budget

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_research`.
Author reviewed: `/root`; the sharper scalar majorant was also supplied
independently by `/root/signed_source`. The reviewer checked the argument
and constants but did not author the note or verifier. This is an internal
AI analytic review, not external human refereeing or formal verification.

**Decision: accept the gauge-uniform full-matrix trace estimate at its
declared scope. It supplies no new bound on an original normalized
physical source or partition ratio.**

## 1. Frozen inputs and exact replay

The reviewed note is `kinetic_budget/full_kinetic_reflection_budget.md`,
SHA-256
`f29a7a0ba6fe2515f62059a5907532d651b383e5bf98a5ec8c4c5d38693c1c3a`.
Its verifier is `kinetic_budget/verify_full_kinetic_reflection_budget.py`,
SHA-256
`3b1b83ec40e5fb34e8adec5603ea9cf1b8cb92d21d376d586ea5aaea98030de9`.

The read-only command `python3 -I -B` reproduced `verification.json`
exactly and passed all 39 declared grouped checks. All author files were
byte-identical before and after execution. The review wrapper initially
looked for a different certificate filename after the verifier had
succeeded; correcting that wrapper path and replaying changed no author
file or scientific assertion. The complete execution receipt and hashes
are in `kinetic_budget_replay.json`. The only change after the first
reviewed proof was its relative link to the companion file; reversing
that link correction exactly reproduces the original reviewed hash. The
current proof hash and regenerated certificate were checked in a further
read-only replay of the unchanged verifier.

I inspected the verifier. Its four-dimensional two-site-period fixture
retains all 48 color-site coordinates and the exact four-spinor tensor
factor. The link rotations are proper, noncommuting, and include the
original antiperiodic seam. The closed-walk trace comparison checks all
powers zero through twelve in that full fixture. Its separate complete
972-eigenvalue fixture retains all spinor and color multiplicities.
These finite checks do not prove the arbitrary-volume estimate; that
proof is reviewed below.

## 2. Scalar majorant and complete Hermitian functional calculus

The original Wilson Hermitian part at zero mass is a nonnegative sum of
all covariant edge squares. At negative mass,

\[
|\operatorname{Re}D_W(m)|-\operatorname{Re}D_W(m)
=2\bigl(|m|I-\operatorname{Re}D_W(0)\bigr)_+.
\]

The matrix positive part is applied to the entire Hermitian matrix.
Neither the action nor the source space is reduced. For every real
scalar \(y\) and \(s>0\),

\[
\max(y,0)\le \frac{e^{sy-1}}s.
\]

For positive \(y\), this is exactly the maximum of
\(y e^{-sy}\), reached at \(y=1/s\). For nonpositive \(y\), it follows
from positivity of the exponential. Applying the scalar inequality to
the full spectral list and tracing gives the note's equation (5).
The heat parameter is auxiliary and changes no physical regulator data.

## 3. Heat trace with every thermal winding retained

Expanding the full covariant adjacency exponential gives a norm-convergent
sum over all closed nearest-neighbor walks. Each walk carries its actual
adjoint parallel transport and actual thermal sign. The modulus of its
color trace is at most three, while its full spinor trace is four.
Therefore its absolute contribution is at most twelve times the
corresponding scalar periodic walk contribution.

The adjacency norm is at most eight, which justifies summing these
coefficientwise bounds in the exponential. The resulting scalar upper
bound can be Fourier diagonalized exactly. It yields

\[
\operatorname{Tr}e^{-s\operatorname{Re}D_W(0)}
\le12\left[\sum_{j=0}^{N-1}
e^{-s(1-\cos(2\pi j/N))}\right]^4.
\]

This comparison does not replace the interacting gauge field by a flat
field, and it does not replace the original thermal partition by a
charged or scalar partition. The signs remain on the left side of the
inequality.

For the scalar sum, the exact sine bound on the half period gives
\(1-\cos(2\pi j/N)\ge8j^2/N^2\). The Gaussian is decreasing, so the
sum over positive integers is bounded by its integral over the positive
half-line. The resulting bound is exactly

\[
1+N\sqrt{\frac\pi{8s}}.
\]

The term one retains the finite-volume zero mode of this auxiliary
comparison; no physical gap is assumed.

## 4. Constants and explicit mass sequence

Combining the preceding inequalities and choosing \(s=3/|m|\) gives

\[
\operatorname{Tr}\bigl(
|\operatorname{Re}D_W(m)|-\operatorname{Re}D_W(m)\bigr)
\le8e^2|m|
\left(1+N\sqrt{\frac{\pi|m|}{24}}\right)^4.
\]

The original uniform mass reflection has exact trace increment
\(24N^4|m|\). Their ratio is bounded by

\[
\frac{e^2}{3}
\left(\frac1N+\sqrt{\frac{\pi|m|}{24}}\right)^4,
\]

and also by one from the scalar inequality
\(|x+m|\le x+|m|\) for \(x\ge0\). The coefficient of \(N^4|m|^3\)
in the new explicit bound is exactly \(e^2\pi^2/72\).
Substituting the test family \(m=-c/\log N\) and taking the stated
uniform upper limit therefore gives exactly \(e^2\pi^2c^3/72\).
This calculation does not identify that test family with a tuned mass.

The flat three-site-period fixture has eight zero eigenvalues of the
complete real part: two periodic net adjoint colors times all four
spinors. All remaining eigenvalues exceed \(1/2592\). At the tested
negative mass its exact trace surplus is consequently

\[
8\cdot\frac2{2592}=\frac1{162},
\qquad
24\cdot3^4\cdot\frac1{2592}=\frac34
\]

for uniform reflection. This explains the exact fixture values without
using a floating-point eigenvalue or exponential calculation.

## 5. No missing normalization is inferred

A bound on the trace of the positive Hermitian correction does not by
itself bound a relative determinant or Pfaffian near an original kernel.
The note gives a complete auxiliary two-coordinate example with fixed
perturbation trace \(2h\) and Pfaffian ratio \(1+h/\epsilon\), which
is unbounded as \(\epsilon\) tends to zero. This example is explicitly
not a Wilson counterexample.

The full kinetic replacement is also not supplied with the original
local canonical transfer factorization merely by being nonnegative in
its Hermitian part. Any claimed bound on its integrated majorant divided
by the original signed physical partition therefore needs another
proved argument. Neither the pointwise source comparison nor this
trace budget closes that step.

The original actual-domain conditioning, physical Ward residual,
compatible tuned trajectory and complete critical source/locality
conditions remain open. This review accepts new auxiliary mathematics
and assigns no milestone credit.
