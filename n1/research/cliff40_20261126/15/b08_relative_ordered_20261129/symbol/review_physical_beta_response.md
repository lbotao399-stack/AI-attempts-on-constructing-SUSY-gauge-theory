# Distinct internal review of the full physical beta response

29 November 2026, America/New_York. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/ordered_symbol`.
Task `cliff40-15`, Issue 149, PR 166. Scientific input:
`6e6b8a885167a7d4005d531344b4b8f713c34380`.

## Scope and attribution

This reviewer independently checked sections 1--5 of
`../thermal/physical_beta_response_at_original_cut.md`, their full
operator derivative and original thermal powers, and the scope of its
section 7. Those calculations and their verifier were written by
`/root/thermal_interference`.

The reviewer authored the sibling local ordered-source identities and
supplied the separate signed-integral identity in section 6, equation
(16), of the thermal note. Equation (16) is therefore excluded from
this review's claim of nonauthor mathematical verification. It requires
the coordinating author's separate check. This division is recorded
in the thermal manuscript itself. This review is an internal AI
mathematical review; it is not external human refereeing or formal
proof certification.

## Frozen evidence

| File under `../thermal/` | SHA-256 |
| --- | --- |
| `physical_beta_response_at_original_cut.md` | `675fe555c77377c710eef97c4bc7df5d76ff14d8eacb27fd498b79137e8a0b49` |
| `verify_physical_beta_response.py` | `628a4f0ae6206ac4883db7da4956796226c72290c64f16bbd9b114c2170b14b7` |
| `verification.json` | `828be35af97c992e920467457d8cab30f923e96b36623573001ffe0a41a84216` |

The reviewer read the complete verifier and reran it successfully.
All four exact check groups pass. Its complete squared norm contains
four ordered electric/magnetic terms, including both mixed terms;
its derivative retains all 24 ordered product-rule words. These are
finite algebra checks, with symbolic thermal powers, rather than an
evaluation of the physical lattice integral.

## 1. Transfer and full marked-current derivative

The original clover curvature in
`../../b08_ordered_current_20261129/physical/inputs/current_and_ward.md`,
equation (4), has no explicit beta factor. The canonical density and its source
dictionary depend on the fixed bare mass, but do not depend on beta.
Thus the magnetic source has exactly the dependence used in the
thermal note.

The potential-centered full magnetic middle is
`v F_m^can[sum_x chi_a^B(x)]`. Applying the two full polar boundary
identities of the immutable kinetic-placement proof gives exactly

\[
T^{1/2}K^{1/2}vF_m^{\mathrm{can}}
\!\left[\sum_x\chi_a^B(x)\right]K^{1/2}T^{1/2}.
\]

The electric part has the same two outer half-powers and the entire
source anticommutator. Since the complete kinetic score commutes with
each original Haar generator, differentiating that middle yields the
score anticommutator in equation (5). The potential response remains
inside the electric Haar anticommutator. Its derivative is

\[
\partial_\beta v
=-\left[\sum_{p\ \mathrm{spatial}}
\left(1-\frac12\operatorname{tr}U_p\right)\right]v.
\]

The sum has exactly `3N^3` plaquettes. The source derivative contains
both left and right kinetic derivatives, this potential term, and the
explicit derivative `-1/beta^2` of the electric coefficient. Equation
(6) retains both outer derivatives. Consequently equations (1)--(6)
are the derivative of the actual complete mark.

The native electric remainder uses only the response of each electric
bond term to its own kinetic bond. The physical beta derivative also
contains every distinct-bond pairing. Neither the spatial potential
term nor those pairings are removed by subtracting the trivial kinetic
eigenvalue derivative. The full-source order is correct throughout.

## 2. Exact original thermal powers and their domains

Substitution of `N=3t` gives

\[
\frac{N-t-2}{2}=t-1.
\]

Thus the original right arc always has an integer power. For even t,
the left arc also has an integer power. For odd t its exact
factorization is

\[
T^{(t-2)/2}=T^{(t-3)/2}T^{1/2}.
\]

The product rule has `(t-3)/2` terms from the first factor; its last
index is `(t-5)/2`, and its right exponent in each term is
`(t-4)/2-q`. These are precisely the indices and exponents in equation
(10). No thermal parity is omitted.

The resolvent formula in equation (11) follows by differentiating
`T(T+sI)^(-1)` in the scalar integral for the square root. Its factor
is `s^(1/2)/pi`. At zero, an adjacent power at least one bounds one
weighted resolvent, while the other contributes at most `1/s`. The
integrand is therefore bounded by a constant times `s^(-1/2)`.
At infinity the two resolvents give `s^(-3/2)`. Both scalar integrals
converge at their stated endpoints.

Every actual use has the adjacent smoothing factors stated in the
note. In particular, the left outer square-root derivative has the
left arc on its left, and the right outer derivative has the right
arc on its right. The two arc powers are at least five and eleven.
At fixed finite N, the kinetic convolution is smoothing and the
canonical Fock space is finite. Additional thermal factors supply
trace convergence. These facts justify the differentiated thermal
pairings without asserting a bounded inverse of T or an independent
unweighted square-root derivative estimate.

## 3. Complete norm, interference and scalar centering

Equation (8) is the exact logarithmic derivative of
`N^3 Z_N c_2(t)`, followed by subtraction of the physical partition
derivative. The electric and magnetic terms are added before both the
norm and the derivative. The full Majorana source order and both
interference terms therefore remain.

Each kinetic half-factor contributes one half to the kinetic
homogeneity degree. The middle current has degree one, and the two
outer transfer half-powers have total degree one. Hence the marked
current has degree two and the original full column has degree

\[
\frac{t-2}{2}+2+\frac{N-t-2}{2}=\frac N2.
\]

The complete centered transfer tangent subtracts
`3N^3 partial_beta log lambda_0` times T. The corresponding squared
current norm derivative and partition derivative each acquire exactly
the scalar subtraction

\[
3N^3\cdot N\,\partial_\beta\log\lambda_0
=3N^4\partial_\beta\log\lambda_0.
\]

Their contributions to `partial_beta log c_2(t)` cancel. Equations
(13)--(15) have the correct coefficients. This scalar cancellation
retains the full source response and both thermal arc derivatives.

The algebraic divided-difference observation in equation (12) is
correct. It supplies no physical bound and is not counted as an
additional Wilson result in this review.

## Decision and remaining acceptance obligation

The reviewed transfer, marked-current, thermal-power and centering
formulas are accepted as exact identities with the stated domains.
The four exact verification groups support their algebra; convergence
of the original thermal formulas is justified by the analytic argument
above. The separately contributed signed-integral equation is outside
this review's nonauthor scope.

Equation (8) controls the form of a real scalar pairing. It contains
no estimate of the complete ordered remainder's squared norm, and
the note proves no sufficiently small signed Ward pairing or physical
mass residual. The surviving complete source double commutators,
source Casimir derivatives, distinct-bond terms, and physical response
terms require their own control at the original cut.

The original alternative route through admissible masses and controlled
physical residuals remains available. This review adds no requirement
for a particular norm argument, endpoint-sign argument, exact root or
uniqueness proof. It changes no ledger, criterion, weight or assessment.
No additional scientific credit, admissible tuned family, vanishing
original mass residual, or full interacting `N=36` integral is asserted.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/ordered_symbol`,
distinct internal reviewer for the explicitly stated nonauthored sections.
