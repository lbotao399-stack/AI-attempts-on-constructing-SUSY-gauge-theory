# Matching the native kernel to the original signed force pairing

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root.
Task cliff40-15, Issue 149, original Wilson--Majorana B08.3.
Scientific input: PR 210 commit
3d430b5561cab427eca7bbcd63b22c6b84837241, tree
acd59d515a3094dd208c9153ff016c16d85e080f.
The first-density-derivative identity used below is the new,
separately attributed result of /root/native_ward_match.

This note matches the actual native two-step-minus-adjacent curvature
kernel to a complete original Haar--Berezin insertion at the original
separated cut. The result retains the original two-gluino source and
an explicit joint four-gluino force source. Both source placements,
both bond orientations and all electric/magnetic interference remain.
It gives an exact signed reduction, not a small relative estimate.
It neither uses nor identifies the different global Haar insertion
whose previously calculated ratio is minus six.

## 1. Original domain, fields and gauge-covariant paths

Keep the complete original family

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le\frac1{2592},\qquad\beta\ge4.
\tag{1}
\]

The running coupling remains exactly \(\beta_N=4\log N\).
The gauge links are periodic and the full Majorana field is
antiperiodic in time. The original full action is

\[
S_{\mathrm{total}}
=\beta\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
+\frac12\lambda^TC D_W(m)\lambda.
\tag{2}
\]

All expectations below are the original normalized signed
Haar--Berezin integral with this action and its original oriented
measure. The original readout is
\(\ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G)\).
The existing derivative \(L_e^k\) changes the selected spatial
link by left multiplication by \(\exp(sT_k)\); \(R_b^k\)
changes the incoming spatial link by right multiplication.
Both hold every original gluino coordinate fixed.

As in the native kernel, U,W,V denote the spatial configurations
on the preceding, central and following slices. The source site x
is on the central slice, e=(x,i) is outgoing and b=(x-e_i,i)
is incoming. The b in a spinor position is the inherited source
spinor index, not that bond.

The following table specifies the full gauge-covariant meaning of
every temporal product. Each listed word is an ordered original
link path based at the central source site x. It includes all
temporal links. The displayed U,W,V expressions are its inherited
temporal-gauge presentation.

| Bond and product | Ordered original path |
|---|---|
| \(W_eU_e^{-1}\) | \( (+i,-0,-i,+0) \) |
| \(V_eW_e^{-1}\) | \( (+0,+i,-0,-i) \) |
| \(V_eU_e^{-1}=(V_eW_e^{-1})(W_eU_e^{-1})\) | \( (+0,+i,-0,-0,-i,+0) \) |
| \(U_b^{-1}W_b\) | \( (-0,-i,+0,+i) \) |
| \(W_b^{-1}V_b\) | \( (-i,+0,+i,-0) \) |
| \(U_b^{-1}V_b=(U_b^{-1}W_b)(W_b^{-1}V_b)\) | \( (-0,-i,+0,+0,+i,-0) \) |

The adjacent paths are exactly the four original electric clover
leaves. The long paths follow by cancelling a link with its adjacent
inverse in their ordered concatenations. No temporal holonomy is set
to the identity in the original integral. Periodic path continuation
and the original fermionic seam signs remain in every occurrence of
the action. Thus the formulas can be proved in the full gauge
integral and then written in the same temporal presentation as
the original transfer kernel.

## 2. The complete density derivative is a joint force source

The exact uncentered source map is the finite Berezin coefficient
in [2, equation (4)]. At fixed mass its coherent outer product and
the canonical rescaling of the gluino do not depend on W.
Differentiation with respect to a central spatial bond therefore
commutes with that complete finite integral. Since the original
canonical gluino is held fixed, the result is

\[
\begin{aligned}
L_e^k F_m^{\mathrm{can}}[\lambda_b^j(x)]
&=-F_m^{\mathrm{can}}\!\left[
\lambda_b^j(x)\,\frac12\lambda^TC(L_e^kD_W(m))\lambda
\right],\\
R_b^k F_m^{\mathrm{can}}[\lambda_b^j(x)]
&=-F_m^{\mathrm{can}}\!\left[
\lambda_b^j(x)\,\frac12\lambda^TC(R_b^kD_W(m))\lambda
\right].
\end{aligned}
\tag{3}
\]

Here the differentiated Wilson matrix denotes the complete original
central-slice spatial hopping terms in the source map. Both
directions on that bond occur. Its coefficient is the restriction
of the full four-dimensional derivative because the other spatial
bonds, temporal links and mass term are independent of this
variation. In particular

\[
\begin{aligned}
L_e^kD_W(m)
&=-\frac12\left[
(1-\gamma_i)L_e^kT_i+(1+\gamma_i)L_e^kT_i^\dagger
\right],\\
R_b^kD_W(m)
&=-\frac12\left[
(1-\gamma_i)R_b^kT_i+(1+\gamma_i)R_b^kT_i^\dagger
\right].
\end{aligned}
\tag{4}
\]

The original shift \(T_i\) and its adjoint act on every site,
spinor and color. The derivative differentiates only their
selected original link occurrence, with the inverse-link sign
fixed by the original Wilson formula.

The original scalar spatial potential is v. Combining its
complete derivative with (3) gives

\[
\begin{aligned}
L_e^k(vF_m^{\mathrm{can}}[\lambda_b^j(x)])
={}&-vF_m^{\mathrm{can}}\!\left[
\lambda_b^j(x)\left\{
\beta L_e^k\sum_{p\ {\mathrm{spatial}}}
\left(1-\frac12\operatorname{tr}_{\mathbf2}W_p\right)
+\frac12\lambda^TC(L_e^kD_W(m))\lambda
\right\}\right],\\
R_b^k(vF_m^{\mathrm{can}}[\lambda_b^j(x)])
={}&-vF_m^{\mathrm{can}}\!\left[
\lambda_b^j(x)\left\{
\beta R_b^k\sum_{p\ {\mathrm{spatial}}}
\left(1-\frac12\operatorname{tr}_{\mathbf2}W_p\right)
+\frac12\lambda^TC(R_b^kD_W(m))\lambda
\right\}\right].
\end{aligned}
\tag{5}
\]

Only the four spatial plaquettes incident on the selected spatial
bond differentiate, but the displayed sum is the full original
spatial action. The two temporal plaquettes have already been
differentiated in the two Wilson kernels in the native reduction;
they are not silently counted a second time in (5).

Equation (5) maps the entire coincident cubic gluino polynomial
jointly. It is not the product of three individually mapped
linear fields. The annihilator-before-density and
density-before-creator source orders, and every induced contact,
remain as in [2, equations (5)--(10)] and [3].
No inverse background Dirac matrix is used. The result remains
valid at all original Dirac kernel strata.

## 3. Exact outgoing identity in the original signed integral

Fix the source site x at time t and one original outgoing bond.
The auxiliary variable s in the following scalar integrals runs
from zero to one; every physical field, mass and coupling remains
fixed. Apply the full-density Ward reduction [1, equation (7)]
and then (5). Before the original Clifford and color contractions,
the exact matrix-valued expectation is

\[
\begin{aligned}
&\left\langle
\frac12\operatorname{tr}_{\mathbf2}\!\left[
T_j\left\{
V_eU_e^{-1}
-\frac{I_2(\beta)}{I_1(\beta)}
(W_eU_e^{-1}+V_eW_e^{-1})
\right\}\right]
\lambda_b^j(x)\chi(0)^T
\right\rangle_m\\
={}&\left\langle
\frac12\operatorname{tr}_{\mathbf2}(T_jV_eU_e^{-1})
\left[
1-2\frac{I_2(\beta)}{I_1(\beta)}\beta
\int_0^1 s^3
e^{-\frac\beta2(1-s)\operatorname{tr}_{\mathbf2}
(W_eU_e^{-1}+V_eW_e^{-1})}\,ds
\right]
\lambda_b^j(x)\chi(0)^T
\right\rangle_m\\
&+2\frac{I_2(\beta)}{I_1(\beta)}
\sum_k\left\langle
\left[
\int_0^1 s^2
e^{-\frac\beta2(1-s)\operatorname{tr}_{\mathbf2}
(W_eU_e^{-1}+V_eW_e^{-1})}\,ds
\right]\\
&\qquad\times
\operatorname{tr}_{\mathbf2}\!\left[
T_j\left(T_kW_eU_e^{-1}-V_eW_e^{-1}T_k\right)
\right]
\lambda_b^j(x)\chi(0)^T\\
&\qquad\times\left[
\beta L_e^k\sum_{p\ {\mathrm{spatial}}}
\left(1-\frac12\operatorname{tr}_{\mathbf2}W_p\right)
+\frac12\lambda^TC(L_e^kD_W(m))\lambda
\right]
\right\rangle_m.
\end{aligned}
\tag{6}
\]

The coefficient of the force contribution is plus twice
\(I_2/I_1\): the native first-density derivative has coefficient
minus twice that scalar, and (5) supplies the other minus sign.
The force is even, so placing it after the ordered two-current
source in (6) introduces no Grassmann permutation sign.
All spinor positions of the complete spectator \(\chi(0)\)
remain.

## 4. Exact incoming identity and both current placements

For the incoming bond the complete calculation is

\[
\begin{aligned}
&\left\langle
\frac12\operatorname{tr}_{\mathbf2}\!\left[
T_j\left\{
U_b^{-1}V_b
-\frac{I_2(\beta)}{I_1(\beta)}
(U_b^{-1}W_b+W_b^{-1}V_b)
\right\}\right]
\lambda_b^j(x)\chi(0)^T
\right\rangle_m\\
={}&\left\langle
\frac12\operatorname{tr}_{\mathbf2}(T_jU_b^{-1}V_b)
\left[
1-2\frac{I_2(\beta)}{I_1(\beta)}\beta
\int_0^1 s^3
e^{-\frac\beta2(1-s)\operatorname{tr}_{\mathbf2}
(U_b^{-1}W_b+W_b^{-1}V_b)}\,ds
\right]
\lambda_b^j(x)\chi(0)^T
\right\rangle_m\\
&+2\frac{I_2(\beta)}{I_1(\beta)}
\sum_k\left\langle
\left[
\int_0^1 s^2
e^{-\frac\beta2(1-s)\operatorname{tr}_{\mathbf2}
(U_b^{-1}W_b+W_b^{-1}V_b)}\,ds
\right]\\
&\qquad\times
\operatorname{tr}_{\mathbf2}\!\left[
T_j\left(U_b^{-1}W_bT_k-T_kW_b^{-1}V_b\right)
\right]
\lambda_b^j(x)\chi(0)^T\\
&\qquad\times\left[
\beta R_b^k\sum_{p\ {\mathrm{spatial}}}
\left(1-\frac12\operatorname{tr}_{\mathbf2}W_p\right)
+\frac12\lambda^TC(R_b^kD_W(m))\lambda
\right]
\right\rangle_m.
\end{aligned}
\tag{7}
\]

The long product, both differentiated inverse signs and the
incoming right generators in (7) are the original ones. Adding
(6) and (7), multiplying by the original
\((\gamma_0\gamma_i)_{ab}\), and summing all x,i,j gives the
entire native source in PR 210's kernel, not a selected color
or orientation.

The same equalities hold when the native source occupies time
zero and the complete timeslice source \(\chi_t\) occupies
time t. Place the entire bracket on the right in its original
transposed source position; do not exchange the two odd
currents. The even force retains the same sign.

Indeed the link supports of the two original marks are contained
in the disjoint time bands \(\{-1,0,1\}\) and
\(\{t-1,t,t+1\}\), modulo N. Since \(t\ge12\) and
\(N-t\ge24\), the opposite current has zero derivative with
respect to the selected central spatial bond for either
placement. This includes all electric clover leaves and the
full spatial sums, and applies equally to odd admitted periods.
There is therefore no omitted opposite-source contact.

## 5. Independent full-action Ward derivation and connected subtraction

Equations (6)--(7) can also be proved before any coherent
integration. The selected link has two temporal plaquettes.
Their action is beta times two minus the corresponding half
trace sum. Multiply the derivative of the adjacent curvature
trace by

\[
\int_0^1s^2e^{-\beta(1-s)z}\,ds,
\qquad
z=\frac12\operatorname{tr}_{\mathbf2}
(W_eU_e^{-1}+V_eW_e^{-1})
\tag{8}
\]

in the outgoing case, and by the explicitly incoming trace sum
in (7) in the incoming case. Here z is only a scalar argument
for verifying the divergence, not an additional physical field.
The complete scalar differentiation is

\[
3\int_0^1s^2e^{-\beta(1-s)z}\,ds
+\beta z\int_0^1s^3e^{-\beta(1-s)z}\,ds=1.
\tag{9}
\]

The SU(2) Laplacian of the adjacent trace is minus three quarters
of that trace. Its gradient contraction with the half trace sum
is one quarter of twice the long trace minus that half trace
sum times the adjacent trace. These are the full matrix
identities [1, equations (5)--(6)], with the different long
product orders for incoming and outgoing bonds.

The divergence of the vector field in (8), multiplied by the
two temporal Wilson factors, is consequently one quarter of
twice the long trace times the beta-weighted cubic integral
minus the adjacent trace. Differentiating the rest of
\(e^{-S_{\mathrm{total}}}\) gives minus the complete force in
(5). The center gluino and opposite current have zero Haar
derivative. Integrating this full divergence over the original
compact link gives (6)--(7), with the same positive force
coefficient. This proof uses no inverse density, no positivity
of a current-weighted law and no motion of a charged operator
through a physical trace.

For completeness, each full vacuum force component obeys

\[
\begin{aligned}
\left\langle
\beta L_e^k\sum_{p\ {\mathrm{spatial}}}
\left(1-\frac12\operatorname{tr}_{\mathbf2}W_p\right)
+\frac12\lambda^TC(L_e^kD_W(m))\lambda
\right\rangle_m&=0,\\
\left\langle
\beta R_b^k\sum_{p\ {\mathrm{spatial}}}
\left(1-\frac12\operatorname{tr}_{\mathbf2}W_p\right)
+\frac12\lambda^TC(R_b^kD_W(m))\lambda
\right\rangle_m&=0.
\end{aligned}
\tag{10}
\]

To prove (10), make a full local gauge change of variables at
the source endpoint x in the original Haar--Berezin integral.
The force transforms in the complete adjoint representation at
that endpoint: a left derivative for the outgoing bond and a
right derivative at the incoming bond's target. The spatial
action, full Majorana action, measure and boundary conditions
are gauge invariant. Its vacuum expectation would therefore be
an invariant adjoint vector. The adjoint representation of SU(2)
has no nonzero invariant vector. This argument is valid for the
original signed measure and uses no probability inequality or
gauge-state deletion.

Thus every force pairing on the right of (6)--(7) may be
written with its explicit connected subtraction: subtract the
expectation of its entire preceding coefficient/two-current
source multiplied by the force's vacuum expectation (10).
That subtracted product is exactly zero. The coefficient and
two-current source must stay together. This is a connected
first-order force identity, not a bound on a cumulant and not
the previously evaluated global score-square-minus-Hessian
insertion.

Individual colored force components are used only inside
these original integral identities. Only the complete color,
spatial and spinor contraction is transported to the physical
Hilbert space.

## 6. Exact placement at the original thermal cut

The native odd source defined by the left sides of (6)--(7)
has the exact two-step kernel proved in PR 210. Under the
complete source map, the right sides have exactly the same
kernel by (3)--(7). The entire one-density polynomial is
inserted before its coherent multiplication with the other
slices. Its complete two- and four-gluino contributions remain.

The original source-bearing sewing theorem [2, equations
(21)--(23)] retains the final temporal holonomy and both
thermal arcs. Therefore this is equality inside the actual
original-cut signed pairing, with denominator

\[
N^3Z_Nc_2(t)
=\sum_a
\left\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2,
\qquad
T_{\chi_a}=T_{\chi_a^E}+T_{\chi_a^B}.
\tag{11}
\]

Spatial translation of the full original integral replaces
the point probe in (6)--(7) by its complete spatial sum with
the exact factor \(1/N^3\). The original ordered-odd trace
formula in [6, equations (5)--(10)] then has its minus sign
cancelled by the complete reflected source/readout relation.
It is this full operation, including the original factor
\(1/Z_N\), that gives the Hilbert--Schmidt pairing divided
by \(N^3Z_N\). No separate sign or volume convention is
introduced for the native source.

To form the relative pairing, replace the complete native
kernel in one argument by the right sides of (6)--(7) under
their joint source map, keep exactly
\(T^{(t-2)/2}\) on its left and
\(T^{(N-t-2)/2}\) on its right, pair with the unchanged
complete-current column in (11), sum all four spinor outputs,
take the real part and divide by (11). The equality holds
before this last normalization and therefore after it.
The opposite source placement has just been proved as well.
No shorter arc, different current or unmarked partition
normalization is substituted.

The spectator is always the entire \(\chi^E+\chi^B\).
Consequently both electric/magnetic interference orders
remain when the two placements are assembled. The individual
force terms after the reduction need not have a separate
reflection sign or positive norm; only their exact complete
sum is identified with the native mark.

## 7. What the reduction proves and leaves open

The actual native kernel is now matched to explicit original
signed joint source-force insertions, with no hidden
fermion-density response. The new formula is pointwise in the
physical beta as an identity; the s integration in (6)--(9)
only evaluates its scalar coefficient at that same beta.
It is not a coupling-window average.

No quantitative smallness follows from this matching. The
spatial force in (5)--(7) carries beta, the complete four-gluino
force is signed, and the scalar coefficients can grow when
the adjacent half trace sum is negative. Their real zero-trace
values are finite, but finite boundedness is not a uniform
current-relative estimate. The original native pairing at
\(\beta_N=4\log N\) still requires a direct signed comparison.

In particular this note does not orient the complete physical
Ward numerator, locate admissible masses or prove the original
N-scaled mass residual limit. The inherited physical
conditioning remains in force. No open scoring leaf is
completed, and no ledger or acceptance criterion is changed.
The mass-response lane and all earlier packets remain separate.

## Sources and verification

1. This packet's ward/full_density_first_derivative_reduction.md,
   equations (2), (5)--(10), by /root/native_ward_match: the new
   exact full-density derivative identity.
2. At the scientific input,
   b08_ordered_current_20261129/thermal/inputs/source_transfer_theorem.md,
   Git blob 75324f1cb1179284b54652d2eb2dc8f16e2087a5:
   uncentered full source coefficient, coincident signs and
   exact temporal sewing.
3. At the scientific input,
   n1/research/intrinsic_covariance_20261125/local_mass_sources.md,
   Git blob e6b20fe67c6b3eb77cd533cd5a42bbae62d88544:
   canonical density, gauge-independent canonical field rescaling,
   and original source dictionary.
4. At the scientific input,
   b08_ordered_current_20261129/physical/inputs/current_and_ward.md,
   equations (1)--(7), (13)--(14):
   full Wilson operator, canonical Haar/Berezin action and sources.
5. At the scientific input,
   b08_connected_ward_20261129/haar/native_ordered_kernel_pairing.md,
   equations (8)--(12): actual native kernel and unchanged arcs.
6. At the scientific input,
   b08_ordered_current_20261129/physical/inputs/physical_current_discrete_wronskian.md,
   equations (5)--(10): original odd order, complete reflected
   current and physical thermal normalization.

Paths beginning with b08 are under
n1/research/cliff40_20261126/15/.
The companion verifier checks the full gauge-covariant path
concatenations, both derivative orientations, the exact joint
Grassmann differentiation sign, and original support/arc
normalization. These finite algebra checks do not evaluate a
compact interacting gauge integral or certify the missing
relative estimate. Analytic scope requires distinct review.

Signed: ChatGPT, GPT-6 Astra Pro, /root.
