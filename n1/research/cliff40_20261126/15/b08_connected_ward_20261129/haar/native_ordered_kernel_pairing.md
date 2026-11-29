# The native ordered electric remainder as a full temporal kernel

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/connected_haar`.
Task `cliff40-15`, Issue 149, original Wilson--Majorana B08.3.
Scientific input: `2ba2f6970e4f4ab87f25911f5f1dcb94287b9151`,
tree `36706dd80a25bc746d3040e3a9e96902b50e7b57`.
This continuation is separate from PR 206 and its mass-response work.

The entire native electric remainder has the exact integral kernel
in equation (8) below. Its coefficient is the two-step temporal
curvature minus `I_2(beta)/I_1(beta)` times the two neighboring
one-step curvatures, for both original bond orientations. The full
canonical source remains between the two Wilson kernels. This
is an identity of the original complete marks and their actual
thermal pairings, not a local-symbol calculation.

The identity exposes the precise source-weighted temporal integral
that a direct relative estimate must control. It does not treat
that signed integral as a probability expectation, bound the
native remainder relative to the complete current, or establish
an original scored leaf.

## 1. Original frame, full kernels and domains

Keep the original family
`3|N`, `N>=36`, `t=N/3`, `|m|<=1/2592`, `beta>=4`.
Use here the original potential-centered presentation

\[
T=(vF_m^{\mathrm{can}})^{1/2}K(vF_m^{\mathrm{can}})^{1/2}.
\tag{1}
\]

This is related to the kinetic-centered presentation of the input
native remainder by the original common polar unitary. Every
transfer factor and the entire marked current are transformed
together. The exact physical partition, norms, signed pairings
and original thermal powers are therefore unchanged [1,
equations (3)--(6)].

The original full spatial gauge configurations `U,W,V` label the
two kernels and their intermediate integral. Their scalar kernel is

\[
K(U,W)=\prod_{e\text{ spatial}}
\exp\left[-\beta\left(1-\frac12
                  \operatorname{tr}_{\mathbf2}(U_e^{-1}W_e)\right)\right].
\tag{2}
\]

It acts as the identity on the complete Fock index before the
canonical density is inserted. All intermediate links are
integrated over their full normalized Haar factors.
The original outgoing and incoming bonds are `e=(x,i)` and
`b=(x-e_i,i)`. The original source spinor b remains a distinct
index when it occurs in a spinor position.

The one-bond kinetic score is the original operator
`partial_beta^(e) log K - (partial_beta log lambda_0) I`.
Its multiplication by K has the exact kernel

\[
\begin{aligned}
&\left(K\left[\partial_\beta^{(e)}\log K
 -(\partial_\beta\log\lambda_0)I\right]\right)(U,W)\\
&\quad=\left[\frac12\operatorname{tr}_{\mathbf2}(U_e^{-1}W_e)
 -\frac{I_2(\beta)}{I_1(\beta)}\right]K(U,W).
\end{aligned}
\tag{3}
\]

Indeed `K partial_beta log K = partial_beta K` for this commuting
one-bond central convolution. Its kernel derivative is
`[tr(U_e^(-1)W_e)/2-1] K`. The exact Bessel identity
`I_1'=I_2+I_1/beta` gives
`partial_beta log lambda_0=I_2/I_1-1`, proving (3).
The same statement applies to the incoming bond b.

The factors in (3) are bounded scalar functions in the original
Haar integral. This fact alone is not a bound in a normalized
signed current functional. In particular the score in (3) is
not moved through the full density or source.

## 2. Full ordered integration by parts

The exact polar factor compositions in [1] turn a kinetic middle
`L_e^k K^(1/2) vF_m^can[lambda] K^(1/2) L_e^ell`, together
with its two outer transfer half-powers, into the entire mark

\[
(vF_m^{\mathrm{can}})^{1/2}
K L_e^k vF_m^{\mathrm{can}}[\lambda_b^j(x)]L_e^\ell K
(vF_m^{\mathrm{can}})^{1/2}.
\tag{4}
\]

All four score orders transform in the same complete factor
composition. No derivative of the polar unitary is being set
to zero. The complete primitive retains its annihilator order
`c^j F_m^can` or creator order `F_m^can c^{j dagger}` through
the original spinor dictionary.

For one outgoing score pair its full middle kernel is exactly

\[
\begin{aligned}
\int dW\,\Biggl\{&
\left(\partial_\beta^{(e)}K(U,W)
 -(\partial_\beta\log\lambda_0)K(U,W)\right)
v(W)F_m^{\mathrm{can}}[\lambda_b^j(x)](W)
 L_{e,W}^j K(W,V)\\
&-(L_{e,W}^j K(U,W))
 v(W)F_m^{\mathrm{can}}[\lambda_b^j(x)](W)
\left(\partial_\beta^{(e)}K(W,V)
 -(\partial_\beta\log\lambda_0)K(W,V)\right)
\Biggr\}.
\end{aligned}
\tag{5}
\]

The first line is the order with the score first and Haar
derivative last. The second is the Haar-first, score-last order,
after one integration by parts on its whole intermediate
product. Its minus sign is the skew Haar sign. The derivative
of `vF_m^can[lambda]` is part of that product rule: it combines
with the derivative of the right kernel to give the complete
total derivative transferred onto the left kernel. It is not
discarded. Replacing both L derivatives and the bond e by R
derivatives and b proves the two incoming score orders.

The two-sided Haar term has full kernel

\[
\begin{aligned}
&(K L_e^k vF_m^{\mathrm{can}}[\lambda_b^j(x)]L_e^\ell K)(U,V)\\
&\quad=-\int dW\,
(L_{e,W}^k K(U,W))
v(W)F_m^{\mathrm{can}}[\lambda_b^j(x)](W)
(L_{e,W}^\ell K(W,V)).
\end{aligned}
\tag{6}
\]

Equation (6) retains the ordered color pair k,ell. No exchange
of noncommuting Haar derivatives is used. The incoming right
generators have the same skew integration sign. All these
identities are on the original full compact kernel integral;
there is no cyclic movement of a charged Haar generator in
the physical trace. Smooth kernels and the full finite Fock
source justify the integrations by parts coefficientwise.

## 3. Every derivative and sign evaluated

With the original normalization `T_j=-i sigma_j/2`, the four
kernel derivatives in (5)--(6) are

\[
\begin{aligned}
L_{e,W}^jK(U,W)
 &=\frac\beta2\operatorname{tr}_{\mathbf2}(T_jW_eU_e^{-1})K(U,W),\\
L_{e,W}^jK(W,V)
 &=-\frac\beta2\operatorname{tr}_{\mathbf2}(T_jV_eW_e^{-1})K(W,V),\\
R_{b,W}^jK(U,W)
 &=\frac\beta2\operatorname{tr}_{\mathbf2}(T_jU_b^{-1}W_b)K(U,W),\\
R_{b,W}^jK(W,V)
 &=-\frac\beta2\operatorname{tr}_{\mathbf2}(T_jW_b^{-1}V_b)K(W,V).
\end{aligned}
\tag{7}
\]

Insert (3) and (7) into every score pair and (6), with exactly
the native coefficients `-1/beta` and `2/beta^2`, and retain
the native minus sign on the incoming epsilon term. The entire
native remainder after the inherited scalar absorption has kernel

\[
\begin{aligned}
&(vF_m^{\mathrm{can}})(U)^{1/2}
\int dW\,K(U,W)
\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\operatorname{tr}_{\mathbf2}\!\Biggl[T_j\Biggl\{
 V_eU_e^{-1}+U_b^{-1}V_b\\
&\qquad\qquad-
\frac{I_2(\beta)}{I_1(\beta)}
\left(W_eU_e^{-1}+V_eW_e^{-1}
             +U_b^{-1}W_b+W_b^{-1}V_b\right)
\Biggr\}\Biggr]\\
&\qquad\qquad\times
v(W)F_m^{\mathrm{can}}[\lambda_b^j(x)](W)
K(W,V)\,(vF_m^{\mathrm{can}})(V)^{1/2}.
\end{aligned}
\tag{8}
\]

Here the square roots in the first and last lines are the
positive full multiplication densities at their stated endpoints.
The source in the middle is the entire original one-density
source, with both coherent orders and all contact coefficients.
All spinor and color contractions occur before the physical
trace or Hilbert--Schmidt pairing.

For an explicit sign check, a product of two SU(2) matrices has
the trace identities

\[
\begin{aligned}
\operatorname{tr}_{\mathbf2}(T_j V_eU_e^{-1})
={}&\frac12\operatorname{tr}_{\mathbf2}(W_eU_e^{-1})
       \operatorname{tr}_{\mathbf2}(T_jV_eW_e^{-1})\\
&+\frac12\operatorname{tr}_{\mathbf2}(V_eW_e^{-1})
       \operatorname{tr}_{\mathbf2}(T_jW_eU_e^{-1})\\
&+\sum_{k,\ell}\epsilon_{k\ell j}
       \operatorname{tr}_{\mathbf2}(T_kW_eU_e^{-1})
       \operatorname{tr}_{\mathbf2}(T_\ell V_eW_e^{-1}),\\[1mm]
\operatorname{tr}_{\mathbf2}(T_j U_b^{-1}V_b)
={}&\frac12\operatorname{tr}_{\mathbf2}(U_b^{-1}W_b)
       \operatorname{tr}_{\mathbf2}(T_jW_b^{-1}V_b)\\
&+\frac12\operatorname{tr}_{\mathbf2}(W_b^{-1}V_b)
       \operatorname{tr}_{\mathbf2}(T_jU_b^{-1}W_b)\\
&-\sum_{k,\ell}\epsilon_{k\ell j}
       \operatorname{tr}_{\mathbf2}(T_kU_b^{-1}W_b)
       \operatorname{tr}_{\mathbf2}(T_\ell W_b^{-1}V_b).
\end{aligned}
\tag{9}
\]

They follow by multiplying the full two-by-two matrices with
the original Pauli identity; no color is omitted. The first
one multiplies `V_e W_e^(-1)` on the left of `W_e U_e^(-1)`;
the second multiplies `U_b^(-1)W_b` on the left of
`W_b^(-1)V_b`. Their different product orders explain the
opposite epsilon signs. The intermediate W cancels from the
two displayed long-link products, but not from the full
canonical source or its two kernels.

## 4. The current and leading mark are also retained exactly

The full electric current mark has the same complete integral
as (8), with its coefficient replaced by

\[
-\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\operatorname{tr}_{\mathbf2}\!\left[
T_j\left(W_eU_e^{-1}+V_eW_e^{-1}
                +U_b^{-1}W_b+W_b^{-1}V_b\right)\right].
\tag{10}
\]

This is equation (8) of the inherited full-current normalization
proof, evaluated with (7). The leading link-conjugated mark in
the exact electric equation has coefficient

\[
-\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\operatorname{tr}_{\mathbf2}
\left[T_j(V_eU_e^{-1}+U_b^{-1}V_b)\right].
\tag{11}
\]

Its sign follows directly from the original outgoing conjugation
`U_e` on the left and `V_e^(-1)` on the right, and the
subtracted incoming conjugation `U_b^(-1)` and `V_b`.
For SU(2), `tr(T_j A^(-1))=-tr(T_j A)`.
Equations (8), (10) and (11) consequently reproduce the entire
absorbed identity with scalar exactly `I_2/I_1`. They introduce
no additional `1/beta` shift or change of current normalization.

## 5. Actual signed pairing at the original cut

The exact original denominator in the frame (1) is still

\[
N^3Z_Nc_2(t)=\sum_a
\left\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2,
\qquad T_{\chi_a}=T_{\chi_a^E}+T_{\chi_a^B}.
\tag{12}
\]

For the native remainder pairing, place the *whole operator*
whose kernel is (8) between `T^((t-2)/2)` and
`T^((N-t-2)/2)`, pair it with the full column in (12), sum all
four spinor outputs, and take the real part. Division by
`N^3 Z_N c_2(t)` is the original signed relative pairing.
This is an exact replacement of the native ordered expression
inside that pairing, not an upper bound obtained by absolute
values. It retains both unequal thermal arcs for even and odd
original periods, every source order, and both mixed
electric/magnetic contributions through the first argument.

The centered kernel multiplier in (3) integrates to zero when
it is paired with a constant and the isolated one-link Wilson
factor. In (8) it is paired instead with a second full Wilson
kernel, the complete canonical source, the outer densities and
the other current with its two arcs. No centering cancellation
for this complete signed source follows from the isolated
constant test.

The product `K(U,W)K(W,V)` is a positive scalar kernel before
inserting the source. Its positivity does not make the actual
W integral in (8) a positive current-conditioned measure:
`F_m^can[lambda_b^j(x)]` is the full odd source map, and the
second current, the two arc factors and the endpoint density
matrices retain their original noncommuting orders. The positive
quantity (12) is obtained only after this complete contraction.

The inherited positive-cut moment bounds concern additional
insertions acting on the already formed complete-current column
in (12). The coefficient in (8) instead sits inside its
one-density source integral. Transporting that coefficient to
an external positive cut would require a proved identity or
bounded comparison between this entire modified source mark
and the original complete-current column. Neither a bounded
scalar coefficient nor the complete-source half-power bound
supplies that comparison. Moving it through the original arc
would also require controlling the corresponding transfer
conjugation; no bounded inverse of T is asserted here.

Equivalently, the missing estimate is now explicit: the full
signed current pairing with the two-step temporal curvature in
(11) must be compared to `I_2/I_1` times the adjacent-curvature
pairing in (10), at the actual denominator (12). The source
and full noncommuting density in their common W integral
remain. A bounded value of each scalar trace in (8) does not
bound this normalized signed difference, and taking separate
absolute source norms would lose the required current scale.

## 6. Relation to the complete Haar and beta identities

The companion `complete_connected_haar_pairing.md` evaluates a
different complete insertion: the square of the original
four-dimensional full-action Haar score minus its Hessian.
It includes the complete quadratic and quartic fermion scores.
Equations (3)--(9) here instead evaluate the one-bond kinetic
score after its original full kernel composition. Neither
source is identified with the other by their being centered.

The common physical beta derivative also changes all other
kinetic factors, the spatial potential, the complete magnetic
mark, both outer half-powers, both arcs and the partition.
Those additional terms are the exact ones retained in the
input full beta-response theorem. This kernel derivation
does not show that they cancel in the native signed pairing.

Thus the native kernel formula supplies a concrete comparison
problem in the original integral. It does not supply a closed
relative bound for that problem, the required physical numerator
orientation, or admissible masses and residuals. No original
acceptance leaf or additional scientific credit is claimed.

## Sources and exact finite checks

All paths are under `n1/research/cliff40_20261126/15/` at the
input commit stated above.

1. `b08_current_transport_20261129/exact_kinetic_placement.md`,
   equations (3)--(6), (10)--(14): complete polar factor
   compositions, leading link conjugations, both source
   orders and original physical arcs.
2. `b08_ordered_current_20261129/source/complete_ordered_remainder_bounds.md`,
   equations (9)--(11): native scalar absorption, complete
   ordered remainder and actual current denominator.
3. `b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md`,
   equations (1), (8): original potential-centered mark and
   full compact-kernel integration by parts for the electric
   current, with its complete differentiated source retained.
4. `b08_relative_ordered_20261129/thermal/physical_beta_response_at_original_cut.md`:
   full common beta derivative and the exact additional terms.

`verify_native_ordered_kernel_pairing.py` checks the complete
ordered integration-by-parts algebra, both noncommuting SU(2)
product orders and all three colors, and the native scalar
absorption with the original boundary and thermal factors.
It does not execute a compact physical integral or assert a
uniform estimate from finite examples.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/connected_haar`.
