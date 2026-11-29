# Actual native kernel: exact full-source transport at the original cut

29 November 2026, America/New_York. Human operator: Li Botao.
AI authors: ChatGPT, GPT-6 Astra Pro, /root,
/root/native_kernel_transport and /root/native_ward_match, attributed
by file. Separately tasked nonauthor AI reviewer:
/root/native_acceptance. These are internal AI reviews, not external
human refereeing or formal proof certification.

Task cliff40-15, Issue 149, original Wilson--Majorana B08.3.
Input: PR 210, commit
3d430b5561cab427eca7bbcd63b22c6b84837241, tree
acd59d515a3094dd208c9153ff016c16d85e080f, including PR 166 at
2ba2f6970e4f4ab87f25911f5f1dcb94287b9151.
This is a separate continuation on
work/149-native-transport-20261129, stacked on
work/149-connected-ward-20261129. PR 206's mass-response work is
neither imported nor modified.

**Result:** the actual native two-step-minus-adjacent curvature
kernel, with its intervening complete fermion density, has two new
exact reductions. One matches it to original signed joint
source-force insertions. The other eliminates its selected bond
integral by derivatives of order at most thirteen. Both are equalities
inside the original signed thermal-cut pairing. No small relative
estimate or scored leaf follows.

## 1. The actual term and its fixed normalization

The complete original domain remains

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad
|m|\le1/2592,\quad\beta\ge4,\qquad\beta_N=4\log N.
\]

For an outgoing original bond \(e=(x,i)\), the native intermediate
integrand contains exactly

\[
\begin{aligned}
&K(U,W)K(W,V)\,
\frac12\operatorname{tr}_{\mathbf2}
\left[T_j\left\{
V_eU_e^{-1}
-\frac{I_2(\beta)}{I_1(\beta)}
 (W_eU_e^{-1}+V_eW_e^{-1})
\right\}\right]\\
&\hspace{30mm}\times
v(W)F_m^{\mathrm{can}}[\lambda_b^j(x)](W).
\end{aligned}
\]

The incoming positive bond \(b=(x-e_i,i)\) has the distinct orders
\(U_b^{-1}V_b\) and \(U_b^{-1}W_b+W_b^{-1}V_b\).
All intermediate links are integrated, and the original endpoint
density factors are retained. The original \((\gamma_0\gamma_i)_{ab}\)
contraction and all original sums remain.

Every reduction is inserted with the unchanged denominator

\[
N^3Z_Nc_2(t)
=\sum_a
\left\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2,
\qquad T_{\chi_a}=T_{\chi_a^E}+T_{\chi_a^B}.
\]

Both source placements, thermal arcs, coherent source orders and
electric/magnetic interference are preserved.

## 2. Proved signed source-force matching

[The first-derivative reduction](ward/full_density_first_derivative_reduction.md)
is a globally regular compact SU(2) integration-by-parts identity.
Its scalar coefficients are the explicit integrals
\(\int_0^1s^2e^{-\beta(1-s)z}\,ds\) and
\(\beta\int_0^1s^3e^{-\beta(1-s)z}\,ds\), where \(z\) is the original
adjacent half-trace sum. They satisfy the exact scalar identity

\[
3\int_0^1s^2e^{-\beta(1-s)z}\,ds
+\beta z\int_0^1s^3e^{-\beta(1-s)z}\,ds=1.
\]

They are entire at \(z=0\), with values \(1/3\) and \(\beta/4\).
They require no nonzero endpoint midpoint.
The parameter \(s\) evaluates a coefficient at the same physical
beta; it does not average different physical couplings.

[The physical matching proof](physical/native_signed_force_pairing.md)
then differentiates the complete uncentered source map:

\[
\begin{aligned}
L_e^k(vF_m^{\mathrm{can}}[\lambda_b^j(x)])
={}&-vF_m^{\mathrm{can}}\!\left[
\lambda_b^j(x)\left\{
\beta L_e^k\sum_{p\ {\mathrm{spatial}}}
\left(1-\frac12\operatorname{tr}_{\mathbf2}W_p\right)
+\frac12\lambda^TC(L_e^kD_W(m))\lambda
\right\}\right].
\end{aligned}
\]

Its incoming identity uses \(R_b^k\) with its original order.
The coincident cubic source is mapped jointly before sewing.
Multiplication by the other original current therefore retains
the complete four-gluino force source and its signs.
No inverse background Dirac matrix is required.

Equations (6)--(7) of that proof give both full signed native
identities, including the long-curvature term, adjacent subtraction,
all scalar coefficients and force derivatives. All temporal links
and the final holonomy remain. Disjoint original source supports
give zero derivative of the opposite current. The point-to-spatial-sum
factor is exactly \(1/N^3\); the original odd-order/reflection sign
is retained in the normalized thermal pairing.

The vacuum expectation of each complete spatial force component
vanishes by local gauge invariance and the absence of an invariant
adjoint vector. Consequently the force contribution has an exact
connected form when its entire preceding coefficient/two-current
source is kept together. This proves matching and connected
subtraction, not smallness of the resulting signed correlation.
It does not identify the different previously evaluated global
Haar insertion at minus six with the native remainder.

## 3. Proved full-source one-link elimination

[The one-link proof](kernel/native_full_source_one_link_reduction.md)
keeps both directed terms of the original Wilson hopping action:

\[
\begin{aligned}
&-\frac14\lambda_x^TC(1-\gamma_i)
 \operatorname{Ad}(W_e)\lambda_{x+e_i}
-\frac14\lambda_{x+e_i}^TC(1+\gamma_i)
 \operatorname{Ad}(W_e)^T\lambda_x\\
&\qquad=-\frac12\lambda_x^TC(1-\gamma_i)
 \operatorname{Ad}(W_e)\lambda_{x+e_i}.
\end{aligned}
\]

The off-diagonal spin-color block has rank \(2\cdot3=6\);
the full antisymmetric matrix on all twenty-four endpoint
Grassmann variables has rank twelve. Its seventh Grassmann power
is zero. Complete Berezin integration thus yields

\[
\deg_{\operatorname{Ad}(W_e)}
F_m^{\mathrm{can}}[\lambda_b^j(x)]\le6.
\]

Every physical fermion mode remains. In fundamental quaternion
coordinates the degree is at most twelve; the actual adjacent
curvature raises it to at most thirteen. This is exact polynomial
dependence, not a large-coupling or finite-character approximation.

Equations (7)--(8) of the one-link proof replace the **entire**
native coefficient multiplied by its complete source with its
matrix differential polynomial applied to the normalized SU(2)
exponential integral. The differentiation order is at most thirteen.
The evaluation point includes both temporal endpoint links and all
four original spatial staples. All six Wilson factors are included.
The entire power-series formula remains valid at zero total staple
sum, including antipodal endpoints. All other gauge links, endpoint
densities and the complete remaining current stay in their original
integral and original order.

## 4. Exact checks and distinct review

| Component | Distinct exact groups | Scope |
|---|---:|---|
| Complete first-density-derivative identity | 4 | Both ordered SU(2) divergence identities, coefficient formulas and exact source tests |
| Full-source one-link elimination | 4 | Full Wilson signs/ranks, all four spatial staples, all 2380 Haar monomials through degree thirteen, complete finite Fock fixture with both source orders |
| Original signed force matching | 4 | Gauge-covariant paths, complete Wilson force, 24-variable graded source differentiation, original reflection and cut normalization |
| Total | **12** | Finite checks supporting the written analytic arguments |

The fixed finite Fock and Grassmann fixtures test exact algebra.
They do not replace the physical theory or execute its interacting
gauge integral. Reviewer replays of these same groups add zero
new groups. The [distinct AI acceptance review](reviews/distinct_acceptance_review.md)
separately assesses the written arbitrary-period arguments,
original physical normalization and original rubric.

Reproduction, with Python and SymPy 1.14.0:

    python3 -I -B n1/research/cliff40_20261126/15/b08_native_transport_20261129/verify_packet.py --replay

The packet verifier checks immutable source hashes, the frozen packet,
its scoped workflow and the preserved discussion prefix. It captures
author receipt writes and compares them without modifying repository
files. This is finite algebra and provenance verification, not a
formal proof-kernel certificate.

## 5. Open estimate and unchanged acceptance

The full signed thermal pairing of the reduced native term still
needs a small bound relative to \(N^3Z_Nc_2(t)\), pointwise at
\(\beta_N=4\log N\), uniformly on the original admitted family.
Neither exact one-link elimination nor the connected first-order
force identity supplies that bound: the spatial force contains beta,
the four-gluino force is signed, and the scalar coefficients can
grow at negative adjacent trace.

No positive-probability inequality is applied to the signed
functional. No coupling-window average is promoted to pointwise
control. No absolute operator bound is offered as the required
relative bound.

The physical numerator signs and an admissible tuned mass or the
original permitted complete controlled-residual alternative remain
open. The already credited B08.3.6 supplier is not counted again.
No uniqueness, spectral-gap or slope condition is added.

\[
\boxed{40.44+0=40.44,\qquad40.48-40.44=\frac1{25}.}
\]

No scored leaf is requested. The ledger, criteria, weights and both
assessment files are unchanged. The full interacting \(N=36\)
integral was not executed.
