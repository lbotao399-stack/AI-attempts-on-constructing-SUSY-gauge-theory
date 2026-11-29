# A first-density-derivative Ward reduction of the actual native kernel

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/native_ward_match`.
Task `cliff40-15`, Issue 149, original Wilson--Majorana B08.3.
Scientific input: PR 210 commit
`3d430b5561cab427eca7bbcd63b22c6b84837241`, tree
`acd59d515a3094dd208c9153ff016c16d85e080f`.
This is separate from the mass-response lane and changes no ledger.

The exact native electric remainder can be reduced, inside its full
original kernel, to a scalar long-curvature term and a **first
derivative of the complete intervening density/source**. The scalar
coefficients below are explicit, entire functions of the original
adjacent trace sum. No second density derivative, unbounded kinetic
score, inverse transfer, endpoint midpoint division, or missing
source derivative occurs in the resulting formula.

The result is an equality of the actual marked operators and hence
of their signed original-cut pairings. It is not a current-relative
smallness estimate. The complete spatial gauge force and canonical
fermion-density derivative remain. Their required signed comparison
with the complete current is still open.

## 1. Original variables and the elementary scalar calculation

Keep `3|N`, `N>=36`, `t=N/3`, `|m|<=1/2592`, `beta>=4`.
All gauge links remain periodic and the complete gluino remains
antiperiodic. Use the original potential-centered transfer

\[
T=(vF_m^{\mathrm{can}})^{1/2}K(vF_m^{\mathrm{can}})^{1/2},
\qquad
K(U,W)=\prod_{e\ {\mathrm{spatial}}}
\exp\left[-\beta\left(1-\frac12\operatorname{tr}_{\mathbf2}
(U_e^{-1}W_e)\right)\right].
\tag{1}
\]

The full spatial configurations U,W,V, outgoing bond e, incoming
bond b, original source spinor indices a,b, and Haar derivatives
`L_e^k`, `R_b^k` have exactly the meanings in [1]. An occurrence
of b as a spinor index remains distinct from the bond subscript.

For the following elementary calculation only, z is a real scalar
argument and s is the integration variable in `[0,1]`. Neither
replaces a physical source or coupling. Differentiation of the
complete elementary integrand gives

\[
\begin{aligned}
&3\int_0^1s^2e^{-\beta(1-s)z}\,ds
+\beta z\int_0^1s^3e^{-\beta(1-s)z}\,ds
=\left[s^3e^{-\beta(1-s)z}\right]_0^1=1,\\
&\left(\partial_z+\beta\right)
\int_0^1s^2e^{-\beta(1-s)z}\,ds
=\beta\int_0^1s^3e^{-\beta(1-s)z}\,ds.
\end{aligned}
\tag{2}
\]

At `z!=0`, the two integrals are explicitly

\[
\begin{aligned}
\int_0^1s^2e^{-\beta(1-s)z}\,ds
&=\frac{(\beta z)^2-2\beta z+2-2e^{-\beta z}}
{(\beta z)^3},\\
\beta\int_0^1s^3e^{-\beta(1-s)z}\,ds
&=\beta\,
\frac{(\beta z)^3-3(\beta z)^2+6\beta z-6+6e^{-\beta z}}
{(\beta z)^4}.
\end{aligned}
\tag{3}
\]

At z=0 their exact values are `1/3` and `beta/4` respectively.
The integral formulas in (2), which are used throughout the
physical identity, are entire and require no division at z=0.
The variable s only specifies these scalar functions. It does not
vary the physical beta of v, the fermion density, the source or
either thermal arc.

## 2. Full SU(2) derivative identities

The original normalization is `T_k=-i sigma_k/2`. For complete
two-by-two matrices the exact contraction is

\[
\sum_k\operatorname{tr}(T_k A)\operatorname{tr}(T_k B)
=-\frac12\operatorname{tr}(AB)
+\frac14\operatorname{tr}(A)\operatorname{tr}(B).
\tag{4}
\]

Here A and B occur only as the arbitrary arguments of this
matrix identity; all physical group products are displayed below.
Every original color is summed. The fundamental Casimir gives

\[
\begin{aligned}
&\sum_k(L_{e,W}^k)^2
\operatorname{tr}_{\mathbf2}
\left[T_j(W_eU_e^{-1}+V_eW_e^{-1})\right]\\
&\qquad=-\frac34\operatorname{tr}_{\mathbf2}
\left[T_j(W_eU_e^{-1}+V_eW_e^{-1})\right],\\
&\sum_k(R_{b,W}^k)^2
\operatorname{tr}_{\mathbf2}
\left[T_j(U_b^{-1}W_b+W_b^{-1}V_b)\right]\\
&\qquad=-\frac34\operatorname{tr}_{\mathbf2}
\left[T_j(U_b^{-1}W_b+W_b^{-1}V_b)\right].
\end{aligned}
\tag{5}
\]

One derivative of an inverse occurrence has the original minus
sign. Equation (4), followed by the SU(2) identity
`A+A^(-1)=tr(A) I`, gives the two exact cross-derivative formulas

\[
\begin{aligned}
&\sum_k
L_{e,W}^k\!\left[\frac12\operatorname{tr}_{\mathbf2}
(W_eU_e^{-1}+V_eW_e^{-1})\right]
L_{e,W}^k\operatorname{tr}_{\mathbf2}
\left[T_j(W_eU_e^{-1}+V_eW_e^{-1})\right]\\
&=\frac14\Bigg[2\operatorname{tr}_{\mathbf2}(T_jV_eU_e^{-1})
-\frac12\operatorname{tr}_{\mathbf2}(W_eU_e^{-1}+V_eW_e^{-1})
\operatorname{tr}_{\mathbf2}
\left[T_j(W_eU_e^{-1}+V_eW_e^{-1})\right]\Bigg],\\[1mm]
&\sum_k
R_{b,W}^k\!\left[\frac12\operatorname{tr}_{\mathbf2}
(U_b^{-1}W_b+W_b^{-1}V_b)\right]
R_{b,W}^k\operatorname{tr}_{\mathbf2}
\left[T_j(U_b^{-1}W_b+W_b^{-1}V_b)\right]\\
&=\frac14\Bigg[2\operatorname{tr}_{\mathbf2}(T_jU_b^{-1}V_b)
-\frac12\operatorname{tr}_{\mathbf2}(U_b^{-1}W_b+W_b^{-1}V_b)
\operatorname{tr}_{\mathbf2}
\left[T_j(U_b^{-1}W_b+W_b^{-1}V_b)\right]\Bigg].
\end{aligned}
\tag{6}
\]

The long products in (6) have the different orders required in
the native remainder. These identities do not replace the group
matrices by their small-field symbols. They are polynomial
identities on the complete compact group, including antipodal
endpoint configurations.

## 3. The exact outgoing source identity

Fix U,V and the other original W links. The product of the two
Wilson kernels has logarithmic W_e derivative equal to beta
times the derivative of the trace sum in the first line of (6).
Insert the first scalar integral from (2), with that exact trace
sum as its argument, next to the derivative of the adjacent
curvature coefficient. Equations (2), (5) and (6) evaluate the
entire Haar divergence. Integrating it by parts against the
complete canonical source gives

\[
\begin{aligned}
&\int dW\,K(U,W)
\operatorname{tr}_{\mathbf2}
\left[T_j(W_eU_e^{-1}+V_eW_e^{-1})\right]
v(W)F_m^{\mathrm{can}}[\lambda_b^j(x)](W)K(W,V)\\
={}&2\operatorname{tr}_{\mathbf2}(T_jV_eU_e^{-1})
\int dW\,K(U,W)
\left[\beta\int_0^1s^3
e^{-\frac\beta2(1-s)\operatorname{tr}_{\mathbf2}
(W_eU_e^{-1}+V_eW_e^{-1})}\,ds\right]
v(W)F_m^{\mathrm{can}}[\lambda_b^j(x)](W)K(W,V)\\
&+4\int dW\,K(U,W)
\left[\int_0^1s^2
e^{-\frac\beta2(1-s)\operatorname{tr}_{\mathbf2}
(W_eU_e^{-1}+V_eW_e^{-1})}\,ds\right]\\
&\qquad\times\sum_k
\left[L_{e,W}^k\operatorname{tr}_{\mathbf2}
\left(T_j(W_eU_e^{-1}+V_eW_e^{-1})\right)\right]
\left[L_{e,W}^k\left(vF_m^{\mathrm{can}}[\lambda_b^j(x)]\right)(W)\right]
K(W,V).
\end{aligned}
\tag{7}
\]

The plus four is fixed by the skew Haar integration sign and
the factor one fourth in (5)--(6). The original odd source is a
finite Fock matrix, not a scalar density. The divergence theorem
applies to each of its matrix entries without changing their
order. The scalar trace functions commute with those entries;
the source itself is never moved past either endpoint matrix.
The original finite Berezin source map [5, equation (4)] uses
a W-independent coherent outer product at fixed mass. Its
canonical rescaling also depends on mass alone. Therefore this
entrywise derivative is taken in the same fixed coherent frame
as the native kernel; it does not omit a link-dependent frame
derivative or differentiate an isolated polar-conjugated source.

Replacing the outgoing products and all L derivatives in (7)
by the incoming products and R derivatives displayed in (5)--(6)
gives the incoming identity with the same plus four. It retains
the incoming long product `U_b^(-1)V_b`, not the outgoing order.

## 4. Entire native remainder after the reduction

Apply (7) and its incoming counterpart to the actual native
kernel [1, equation (8)]. The resulting whole kernel is

\[
\begin{aligned}
&(vF_m^{\mathrm{can}})(U)^{1/2}
\int dW\,K(U,W)\,
\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}\Bigg\{\\
&\quad\operatorname{tr}_{\mathbf2}(T_jV_eU_e^{-1})
\left[1-2\frac{I_2(\beta)}{I_1(\beta)}\beta
\int_0^1s^3e^{-\frac\beta2(1-s)\operatorname{tr}_{\mathbf2}
(W_eU_e^{-1}+V_eW_e^{-1})}\,ds\right]
v(W)F_m^{\mathrm{can}}[\lambda_b^j(x)](W)\\
&\quad-4\frac{I_2(\beta)}{I_1(\beta)}
\left[\int_0^1s^2e^{-\frac\beta2(1-s)\operatorname{tr}_{\mathbf2}
(W_eU_e^{-1}+V_eW_e^{-1})}\,ds\right]\\
&\qquad\times\sum_k
\left[L_{e,W}^k\operatorname{tr}_{\mathbf2}
\left(T_j(W_eU_e^{-1}+V_eW_e^{-1})\right)\right]
\left[L_{e,W}^k\left(vF_m^{\mathrm{can}}[\lambda_b^j(x)]\right)(W)\right]\\
&\quad+\operatorname{tr}_{\mathbf2}(T_jU_b^{-1}V_b)
\left[1-2\frac{I_2(\beta)}{I_1(\beta)}\beta
\int_0^1s^3e^{-\frac\beta2(1-s)\operatorname{tr}_{\mathbf2}
(U_b^{-1}W_b+W_b^{-1}V_b)}\,ds\right]
v(W)F_m^{\mathrm{can}}[\lambda_b^j(x)](W)\\
&\quad-4\frac{I_2(\beta)}{I_1(\beta)}
\left[\int_0^1s^2e^{-\frac\beta2(1-s)\operatorname{tr}_{\mathbf2}
(U_b^{-1}W_b+W_b^{-1}V_b)}\,ds\right]\\
&\qquad\times\sum_k
\left[R_{b,W}^k\operatorname{tr}_{\mathbf2}
\left(T_j(U_b^{-1}W_b+W_b^{-1}V_b)\right)\right]
\left[R_{b,W}^k\left(vF_m^{\mathrm{can}}[\lambda_b^j(x)]\right)(W)\right]
\Bigg\}\,K(W,V)(vF_m^{\mathrm{can}})(V)^{1/2}.
\end{aligned}
\tag{8}
\]

The coefficient outside braces remains one half. Thus the
first-derivative terms have total coefficient minus twice
`I_2/I_1`, not minus four. The two original bond orientations
have both been included explicitly. No source derivative was
cancelled by comparing a local symbol, and no replacement of
the signed source by its norm or by a constant occurred.

Equation (8) is a first-derivative reduction of the complete
native second-order ordered expression. The input formula had
the complete source between scores and Haar derivatives; its
exact kernel [1] and the new identity (7) together evaluate
those operators while retaining the full density response.

## 5. Complete spatial and fermionic responses remain

The spatial potential is the original full plaquette factor.
For either original derivative, the source product rule is

\[
\begin{aligned}
L_e^k(vF_m^{\mathrm{can}}[\lambda_b^j(x)])
={}&v\,L_e^kF_m^{\mathrm{can}}[\lambda_b^j(x)]\\
&-\beta v\left[L_e^k\sum_{p\ {\mathrm{spatial}}}
\left(1-\frac12\operatorname{tr}_{\mathbf2}W_p\right)\right]
F_m^{\mathrm{can}}[\lambda_b^j(x)],\\
R_b^k(vF_m^{\mathrm{can}}[\lambda_b^j(x)])
={}&v\,R_b^kF_m^{\mathrm{can}}[\lambda_b^j(x)]\\
&-\beta v\left[R_b^k\sum_{p\ {\mathrm{spatial}}}
\left(1-\frac12\operatorname{tr}_{\mathbf2}W_p\right)\right]
F_m^{\mathrm{can}}[\lambda_b^j(x)].
\end{aligned}
\tag{9}
\]

Each derivative of a spatial plaquette differentiates every
occurrence of that bond with its original orientation. The
canonical density derivatives in (9) act on the complete
fermion operator and all its induced coefficients. They are
not derivatives of a vacuum determinant substituted for that
operator. The canonical source dictionary [2, equation (11)]
keeps respectively

\[
\begin{aligned}
L_e^k(c^jF_m^{\mathrm{can}})&=c^jL_e^kF_m^{\mathrm{can}},&
L_e^k(F_m^{\mathrm{can}}c^{j\dagger})
&=(L_e^kF_m^{\mathrm{can}})c^{j\dagger},\\
R_b^k(c^jF_m^{\mathrm{can}})&=c^jR_b^kF_m^{\mathrm{can}},&
R_b^k(F_m^{\mathrm{can}}c^{j\dagger})
&=(R_b^kF_m^{\mathrm{can}})c^{j\dagger}.
\end{aligned}
\tag{10}
\]

All rows are finally assembled with the original spinor
permutation and signs. Both orders are retained in (8)--(10).
The annihilator and creator matrices in this fixed original
coherent frame do not depend on W; the density does.

There is no smallness inference from a nominal inverse-beta
coefficient. Equation (9) contains beta times the full spatial
force. Moreover the scalar functions in (2) grow on negative
trace sums; their finite-regulator boundedness is not a uniform
small-error estimate. At trace sum zero their values are exactly
`1/3` and `beta/4`. At antipodal endpoints `V_e=-U_e`, the
outgoing trace sum vanishes identically and the long trace is
zero. The outgoing part of (8) is then precisely its retained
first-density-derivative term; it is not asserted to vanish.
The same statement holds on the incoming bond.

## 6. Original signed pairing and unchanged acceptance

The W variables in (7)--(8) belong to the internal central
slice of the same original two-step mark. The endpoint factors
and thermal arcs depend on U,V and the external slices. Hence
the identity is an equality of the full marked operators before
inserting either arc. No derivative has been moved through a
thermal power and no inverse of T has been introduced.

Place the entire operator with kernel (8) between the original
arc powers and pair it with the complete current column. The
original normalization remains exactly

\[
\sum_a\left\|
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2
=N^3Z_Nc_2(t)>0,
\qquad T_{\chi_a}=T_{\chi_a^E}+T_{\chi_a^B}.
\tag{11}
\]

The real Hilbert--Schmidt pairing with (8), summed over all
original output spinors and divided by (11), is exactly the
original signed native-remainder pairing. Both unequal arcs,
both coherent source orders and both electric/magnetic
interference terms remain. All intermediate links and Fock
occupations remain. At each fixed finite regulator, compactness,
smoothness and the finite Fock space justify the kernel
integrations and their full physical contraction.

The formula supplies a direct reduction for the actual term.
It does not identify it with the unrelated full-action Haar
score-square-minus-Hessian insertion whose connected value is
-6, and it does not use the sign of any current-weighted gauge
functional. The auxiliary scalar integrals in s are exact
coefficient formulas at the fixed physical beta. They are not
a coupling-window estimate or a change of the prescribed
coupling trajectory.

The missing quantitative assertion is a bound on the whole
signed scalar-plus-full-density-derivative pairing in (8), at
the denominator (11), when `beta_N=4 log N`. The complete
spatial force, canonical fermion response and their
interference still have to be controlled together. No actual
numerator sign, admissible tuned mass, or N-scaled residual
theorem follows. No original scored leaf is claimed.

## Immutable inputs and verification

All paths below are under `n1/research/cliff40_20261126/15/` at
the scientific input stated above.

1. `b08_connected_ward_20261129/haar/native_ordered_kernel_pairing.md`,
   equations (1)--(12): the actual native kernel, full source,
   both orientations and original signed thermal pairing.
2. `b08_current_transport_20261129/exact_kinetic_placement.md`,
   equations (1)--(4), (11)--(13): full canonical source
   dictionary, polar placement and thermal powers.
3. `b08_ordered_current_20261129/physical/inputs/current_and_ward.md`,
   equations (1)--(7), (13): original gauge action, full
   source, Haar derivative and complete finite Ward rules.
4. `b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md`,
   equations (1), (8), (16)--(17): full potential-centered
   current kernel, density derivatives and actual normalization.
5. `b08_ordered_current_20261129/thermal/inputs/source_transfer_theorem.md`,
   equations (4), (8), (22)--(23): the fixed-frame finite
   Berezin map, ordered coherent source and full thermal sewing.
   Git blob `75324f1cb1179284b54652d2eb2dc8f16e2087a5`.

`verify_full_density_first_derivative_reduction.py` checks the
matrix contraction and complete left/right gradient identities,
the exact scalar integrals and their removable values, the
ordered full-density integration-by-parts signs, and both
source orders with the full spatial-force product rule and
original thermal powers. The analytic compact-integration
argument supplies arbitrary-period validity. No full
interacting compact integral or formal proof kernel is run.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/native_ward_match`.
