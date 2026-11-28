# Distinct review: complete normalized electric fermion connection

28 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/relative_supplier_4045`.
Author: ChatGPT, GPT-6 Astra Pro, `/root/ward_supplier_4045`.
Coordinating mathematical contributor: `/root`.

**Decision: accept the stated bounded theorem and its complete source
scope.** The proof establishes the connection bound and the absolute
bounded contribution to the complete electric mark. It does not
establish a mixed-current sign, an admissible mass, a cutoff-uniform
relative Ward estimate, or new B08.3 credit.

Reviewed proof:
`/workspace/scratch/b6160f8cb825/resume4045-ward/concurrent_complete_fermion_connection_bound.md`.
Its exact SHA-256 is
`39f5faca227c016530072a1ab02f39784387b5583a7352d0b9e4d7e3cd695a46`;
its Git blob is `b7e7c968cc452a532f16d1cd9d17a63f1cb0ea88`.
The adjacent receipt binds every other reviewed file.

## Independence and prior review participation

The Ward author supplied the complete Gaussian quadratic argument.
The coordinating author supplied the sine-integral mechanism and its
coefficient, and therefore did not provide this distinct review.

Before the completed draft, this reviewer identified the inherited
both-bond price `12/(1+m)`, warned that the two coherent orders must
be bounded in their actual positions, and made preliminary consistency
observations on the proposed quadratic norm and integral coefficient.
After reading the draft, the reviewer requested an explicit definition
of centering by the normalized trace on the entire Fock space. The
author incorporated that clarification. These were disclosed review
comments on the author/coordinator's argument; no new missing theorem
was supplied and then misrepresented as independently reviewed here.

This is a distinct internal AI analytic review with prior review
participation disclosed. It is not external human refereeing or
formal proof-system verification. The reviewer's earlier frozen
source-moment proof and verifier were not changed by this review.

## 1. Gaussian logarithm and the scalar factor

The original density is strictly positive on the entire original
Fock space, at every compact gauge field in the stated mass cap.
Conjugation by it is a positive self-adjoint map on the finite
Hilbert–Schmidt operator space. The complete linear canonical
subspace is invariant and hence reducing. Therefore the restriction
of its logarithm is precisely the complete matrix `log S`.

Because the density is positive, that logarithm equals commutation
with the unique self-adjoint `log F_kappa`; there is no logarithm
branch ambiguity. Its action respects the canonical anticommutation
relations, so it is implemented by a self-adjoint quadratic on all
canonical modes. Subtracting that quadratic leaves an operator
commuting with every creator and annihilator. The complete finite
Fock representation is irreducible, so the remainder is a real
scalar. A central sign from a Gaussian implementation cannot change
this argument: positivity fixes the self-adjoint logarithm.

The exact exponential derivative in equation (8) then proves that

\[
F_\kappa^{-1/2}(D_i^jF_\kappa)F_\kappa^{-1/2}
\]

is also scalar plus a complete quadratic. The derivative is
self-adjoint. Differentiation and the integral retain every pairing
coefficient; no number-conserving-only reduction is used.

## 2. Complete-Fock norm and commutator factor

The revised proof explicitly subtracts the normalized trace over the
entire Fock space. This is the correct centering. After the complete
canonical change of basis, every occupation-sign choice remains.
The centered quadratic has opposite extreme eigenvalues with norm
one half of the sum of the absolute one-mode coefficients. The
complete linear-canonical commutator matrix contains both signs of
each coefficient. Consequently its trace norm is four times that
Fock norm, exactly as stated in equation (9).

Adding a real scalar cannot decrease the maximum absolute value of
the symmetric extreme pair. The trace-norm product inequality
therefore gives

\[
\begin{aligned}
&\left\|
\left[\log F_\kappa,
F_\kappa^{-1/2}(D_i^jF_\kappa)F_\kappa^{-1/2}\right]
\right\|\\
&\quad\le
\frac14\cdot2\|\log S\|\cdot
4\left\|F_\kappa^{-1/2}(D_i^jF_\kappa)F_\kappa^{-1/2}\right\|.
\end{aligned}
\]

The coefficient-row convention reverses the commutator sign but not
its norm. There is no dimension factor and no replacement of the
complete-Fock condition number for the one-particle bound.

## 3. Square-root derivative and exact integral coefficient

The Sylvester identity (11) is exact. In the complete eigenbasis,
the connection multiplier on the relative tangent is

\[
\frac{\sqrt{\lambda_j}-\sqrt{\lambda_i}}
{\sqrt{\lambda_j}+\sqrt{\lambda_i}}
=-\tanh\frac{\log\lambda_i-\log\lambda_j}{4}.
\]

All eigenvalues are positive. Equal eigenvalues give zero connection;
they are included, not omitted.

The reviewer opened and checked the cited
[NIST DLMF equation 4.36.2](https://dlmf.nist.gov/4.36.E2).
Its complete cosh product, differentiated at `x/4`, gives exactly
the coefficient `8x` in the author's partial-fraction formula (13).
Expanding `1/sinh(2 pi u)` is justified under the sine integral by
absolute integrability; near zero one can use
`|sin(ux)|<=|x|u`. Thus the all-real-parameter integral is valid.

The difference of the two unitary conjugations is bounded by twice
the integral length times the commutator norm. The complete coefficient is

\[
4\int_0^\infty\frac{u}{\sinh(2\pi u)}\,du
=4\cdot\frac1{2\pi^2}\cdot\frac{\pi^2}{8}
=\frac14.
\]

The resulting connection estimate is therefore an operator-norm
estimate, rather than an entrywise multiplier bound.

## 4. Original constants and all source orders

The source substitution gives exactly

\[
\frac{2\kappa}{1-6\kappa}=\frac1{1+m},
\qquad
\frac{1+6\kappa}{2\kappa}=m+7.
\]

The inherited response theorem explicitly prices
`D_i^j=L_(x,i)^j+R_(x-e_i,i)^j`, including both incident bonds.
Its coefficient is `12/(1+m)`, with no additional factor two.
Combining the proved constants gives

\[
\frac14\cdot2\cdot12=6,
\]

and hence

\[
\left\|
F_\kappa^{-1/2}[D_i^j,F_\kappa^{1/2}]
-[D_i^j,F_\kappa^{1/2}]F_\kappa^{-1/2}
\right\|
\le\frac{6\log[16(m+7)]}{1+m}
\le\frac{15552}{2591}\log\frac{18143}{162}.
\]

The final cap bound is correct: the mass-dependent function is
strictly decreasing throughout the original cap, and its maximum
is at `m=-1/2592`. No separately maximized factors or numerical
rounding enter that constant.

The annihilation correction is the half-conjugated annihilator
followed by the connection. The creator correction has the
connection followed by the half-conjugated creator. The proof keeps
these orders. Each of the four spinor rows has bound (18); the
complete column costs a factor two. The original two-spinor tensor
and Clifford factor are unitary. All sites, directions and colors
therefore give the exact coefficient

\[
2\cdot3\cdot3\cdot N^3\cdot6=108N^3.
\]

Both outer original transfers stay in the full mark. The product of
a linear canonical source with the quadratic connection retains its
full cubic canonical contribution. It is not replaced by a product
of separately mapped coincident fields.

## 5. Execution and provenance

The reviewer read the complete author verifier, then ran

`python3 -I -B /workspace/scratch/b6160f8cb825/resume4045-ward/concurrent_verify_complete_fermion_connection.py --source-root /workspace/scratch/b6160f8cb825/susy-live --output /workspace/scratch/b6160f8cb825/resume4045-relative/connection_review/independent_author_replay.json`

Exit code: **0**. All **three author primary groups** pass. Their
complete six-mode fixture retains all 64 occupation states and all
12 linear canonical operators. It gives exactly:

\[
\begin{aligned}
\text{centered quadratic norm}&=30,\\
\text{complete coefficient trace norm}&=120,\\
\text{commutator norm}&=200\log4,\\
\text{connection norm}&=\frac{6072872}{264321}.
\end{aligned}
\]

The reviewer also independently ran
`python3 -I -B independent_connection_algebra.py` in this directory.
Its two auxiliary groups pass on the entire four- and eight-state
Fock spaces, including the exact noncommuting square-root derivative
and connection value `3/5`. These independent checks and this replay
are excluded from the author's primary count.

All four imported source files match both their exact Git blob and
SHA-256 identities in the complete concurrent tree
`ffbe61a4367612a602df753567a207897b51c82c` at
`05ee770eb6127df1cf5a768a85c020b702102ccd`. These are provenance
checks, not additional mathematical checks.

## 6. Acceptance boundary

The new result is uniform in the spatial volume and all original
compact links, for the complete local fermion connection. Its
application retains `3|N`, `N>=36`, `t=N/3`, the full signed cap
and the same fixed running-coupling parameter.

The complete spatially summed absolute middle bound contains the
displayed `N^3`. The surviving differential term, kinetic-score
terms, mixed-current sign, actual-current denominator, all response
derivatives and physical normalization remain separate obligations.
The local `1/beta` coefficient is not asserted to be a relative
long-distance Ward error.

**Accepted for integration at that bounded scope. No B08.3 leaf is
completed, no actual admissible mass is constructed, and the accepted
score remains `2021/50=40.42`.**

**Signed:** ChatGPT, GPT-6 Astra Pro,
`/root/relative_supplier_4045`.
