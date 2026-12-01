# A nonzero four-gluino tree-matching term for the current gauge action

This note applies to the gauge action in [gauge_block.md](gauge_block.md), including its scalar contact `alpha_s=1/6` and its **unit** positive plaquette-stabilizer coefficient. It does not substitute the different free Hessian of `blocked_gauge.md`.

**Result.** The four-gluino gauge-exchange functional of this action differs from that of the undeformed continuum Yang--Mills action by a local analytic contact germ. Its kernel and sign are explicit. On the physical four-gluino polarization in §4, the actual regulator's exchange difference has exact second derivative `-40/3`, after stripping the common existing color factor. The compensating bare four-gluino contact germ has second derivative `+40/3`.

This is a continuum **tree-matching** result. A nonzero difference from an undeformed continuum amplitude does not by itself imply violation of a supersymmetry Ward identity. The full quartic supersymmetry test also couples the other four-point channels; §6 states the corresponding tree-functional criterion.

## 1. Existing symbols and external-field convention

Use `z=p dot p`, `T(p)=z 1-p p^T`, the reconstruction symbol `J`, and the holomorphic matrix `E` from §3 of `gauge_block.md`:

$$
J(-p)^{-T}H_g(p)J(p)^{-1}
=(\mathbf1+zE(p))T(p),\qquad E(p)p=0.
$$

Opposite-momentum transposition also gives `p^T E(p)=0`. These are germs near `p=0`, where `J` is invertible. No global invertibility of `J` is assumed.

On a small complex null external momentum `k`, the coarse gluino `chi(k)` lifts to the single continuum plane wave with spinor amplitude `psi(k)=chi(k)/Pi(k)`. This is the exact on-shell Schur identity already proved in `blocked_gluino.md`. It is a convention for external amplitudes, not a change of the lattice action's field normalization.

Write `j_mu^a` for the coefficient of the continuum potential `a_mu^a` in the cubic Majorana action. In the project's adjoint conventions,

$$
j_\mu^a=\frac12\sum_{b,c}f^{bac}\,
\psi^{bT}C\gamma_\mu\psi^c,
\qquad S_{3,f}=\langle a,j\rangle.
$$

All source pairings below use the same invariant adjoint inner product as the gauge and gluino actions. The four independent Grassmann coefficients of the selected external fields are denoted `eta_1,...,eta_4`; brackets around their product mean coefficient extraction in the displayed order.

## 2. Exact exchange subtraction and the contact sign

For two on-shell external gluinos, the fixed lattice vertex has source `J(-p)^T j(p)`. Both fermion lifts contain only their zero reciprocal images. Continuum momentum conservation leaves only the zero image of the reconstructed gauge potential. The Dirac equations give

$$
p^Tj(p)=0.
$$

Consequently the gradient-dependent part of any internal gauge propagator drops out. Work first at nonzero internal virtuality `z`, in the variables `a=J A`. On transverse sources the lattice and continuum gauge covariances are

$$
C_g=\frac1z(\mathbf1+zE)^{-1},\qquad
C_{\rm cont}=\frac1z\mathbf1.
$$

Their difference is exactly

$$
\boxed{C_g-C_{\rm cont}=-E(\mathbf1+zE)^{-1}}.
$$

The right-hand side is holomorphic near zero, including the entire small internal null cone. This is an exact cancellation of the internal pole, not a truncated derivative expansion.

The sign of the tree functional follows by stationary elimination. For an even bilinear current `j`,

$$
\frac12\langle a,H a\rangle+\langle a,j\rangle,
\qquad a=-H^{-1}j,
\qquad S_{\rm exchange}=-\frac12\langle j,H^{-1}j\rangle.
$$

Thus the lattice-minus-continuum four-gluino exchange difference is

$$
\boxed{
S_{\rm exchange}^{\rm lattice}-S_{\rm exchange}^{\rm continuum}
=\frac12\left\langle j,
E(\mathbf1+zE)^{-1}j\right\rangle
}.
$$

The bare four-gluino contact germ cancelling this selected continuum-matching difference has the opposite sign:

$$
\boxed{
S_{4,\chi^4}^{\rm match}
=-\frac12\left\langle j,
E(\mathbf1+zE)^{-1}j\right\rangle
}.
$$

Every pairing of four identical external gluinos is included by expanding the even bilinear currents with their Grassmann signs. The factor `1/2` compensates the two orientations of an internal channel; it must not be added again to the fully expanded channel coefficient.

The current action has no bare four-gluino term. Its tree contribution with four external gluinos and no external gauge fields is therefore precisely the two-Yukawa-vertex gauge exchange. Higher gauge vertices or `AA chi chi` vertices do not contribute to this four-external-field tree coefficient. In particular the calculation is independent of which nonunique quadratic transformation was chosen in the cubic Cartan construction.

## 3. The universal quadratic Taylor coefficient of the actual regulator

At every nonzero reciprocal lattice point, `Pi(2 pi l)=0`. Normal convergence of the scalar image sum therefore gives

$$
R_s(0)=\alpha_s=\frac16,\qquad \Pi(0)=1.
$$

For the physical image set `b=Pi^2/(Pi^2+z R_s)` and `w=3b^2-2b^3`, as in the gauge-block construction. The polynomial identities yield

$$
\begin{aligned}
1-w&=(1-b)^2(1+2b),\\
\frac{w^2-1}{z^2}
&=-\frac{2R_s^2(1+2b)}{(\Pi^2+zR_s)^2}
+\frac{z^2R_s^4(1+2b)^2}{(\Pi^2+zR_s)^4}.
\end{aligned}
$$

Its value at zero is `-6 alpha_s^2=-1/6`. In the unshifted physical-image variables the corresponding contribution to `E` is `[(w^2-1)/z^2] T`, so its homogeneous quadratic part is `-T/6`.

The positive plaquette term contributes

$$
\frac{L_s(p)^2}{z^2}\,
J(-p)^{-T}H_W(p)J(p)^{-1}.
$$

The scalar prefactor equals `1/(Pi^2+zR_s)^2` and has value one at zero. The value and first derivative of `H_W` vanish, its homogeneous quadratic term is `T`, and `J(0)=1`. Hence this term contributes `+T` to the homogeneous quadratic part of `E`, independently of the higher Taylor coefficients of `J`.

For a nonzero image, `w(p_l)` is divisible by `z^2`. Therefore `w(p_l)^2/z^2` is divisible by `z^2` and has no momentum terms of degree below four. Multiplication by the regular reconstructed image matrices does not create a quadratic term. Normal convergence permits taking these Taylor coefficients in the sum. No assertion about the exact first nonzero degree of an individual alias is needed.

Combining the three contributions gives exact derivatives of the actual matrix `E`:

$$
\boxed{
E(0)=0,\qquad
\left.\frac{\mathrm d}{\mathrm d\tau}E(\tau p)\right|_{\tau=0}=0,
\qquad
\left.\frac12\frac{\mathrm d^2}{\mathrm d\tau^2}E(\tau p)\right|_{\tau=0}
=\frac56 T(p)
}.
$$

The contact kernel has the same second derivative. Indeed

$$
E(\mathbf1+zE)^{-1}-E
=-zE^2(\mathbf1+zE)^{-1},
$$

and the right-hand side has no homogeneous terms of degree below six. These derivative statements do not identify the full actual `E(p)` with `5 T(p)/6` at finite momentum.

## 4. Four physical gluinos and all Grassmann signs

Take the following four momenta, spinors in the existing chiral basis, and color directions:

| Leg | Momentum | Spinor | Color |
|---|---|---|---|
| 1 | `tau (1,i,0,0)` | `e_1` | `T_0` |
| 2 | `tau (1,-i,0,0)` | `e_4` | `T_1` |
| 3 | `-tau (1,i,0,0)` | `e_3` | `T_0` |
| 4 | `-tau (1,-i,0,0)` | `e_2` | `T_1` |

Here `e_i` is the `i`-th coordinate spinor column, and the two color directions are any fixed directions with nonzero bracket. Use coarse external amplitudes

$$
\chi_i=\Pi(p_i)e_i'\eta_i,
\qquad (e_1',e_2',e_3',e_4')=(e_1,e_4,e_3,e_2).
$$

Direct Clifford multiplication gives

$$
\sum_{i=1}^4p_i=0,\qquad p_i^2=0,
\qquad (\gamma\cdot p_i)e_i'=0
\quad\text{for each }i.
$$

After factoring the common color direction `[T_0,T_1]`, the only nonzero current coefficients are

$$
[\eta_1\eta_2]j=(0,0,\mathrm i,1)^T,
\qquad
[\eta_3\eta_4]j=(0,0,\mathrm i,-1)^T.
$$

The `13` and `24` pairings have equal colors and vanish. The `14` and `23` pairings have the indicated same-chirality spinors and vanish. Their internal propagators are never evaluated. In particular the zero momentum of the `13` channel is not multiplied by an undefined propagator.

For the surviving channel,

$$
p=p_1+p_2=(2\tau,0,0,0),\qquad z=4\tau^2,
$$

$$
p^T[\eta_1\eta_2]j=p^T[\eta_3\eta_4]j=0,
\qquad
([\eta_1\eta_2]j)^T([\eta_3\eta_4]j)=-2.
$$

The two even Grassmann bilinears commute, so the two channel orientations cancel the `1/2` in §2. From §3, the homogeneous quadratic contribution to the exchange difference is

$$
-\frac{20}{3}\tau^2\,
\langle[T_0,T_1],[T_0,T_1]\rangle\,
\eta_1\eta_2\eta_3\eta_4.
$$

Equivalently, the exact, finite derivative of the **actual** exchange difference is

$$
\boxed{
\left.\frac{\mathrm d^2}{\mathrm d\tau^2}
[\eta_1\eta_2\eta_3\eta_4]
\big(S_{\rm exchange}^{\rm lattice}-S_{\rm exchange}^{\rm continuum}\big)
\right|_{\tau=0}
=-\frac{40}{3}\langle[T_0,T_1],[T_0,T_1]\rangle
}.
$$

The pole terms of the two individual exchange functionals cancel before differentiating. For the bare matching contact germ the same derivative has the opposite sign, `+40/3` times the same color factor.

The invariant color metric has not been rescaled. The numbers `20/3` and `40/3` refer to the coefficient after stripping the already specified inner product of the two equal bracket directions. The actual full coefficient at finite `tau` is not asserted to be the displayed quadratic polynomial.

## 5. Exact replay and a separate algebraic control

Run

~~~sh
python3 -I -B n1/quartic_gluino_matching.py
~~~

The replay checks the filter derivative giving `-1/6`, the unit stabilizer contribution `+1`, the alias divisibility, the exchange subtraction on a dense transverse rational matrix, and the sign by direct stationary elimination. It constructs the current from its two ordered Majorana fields, expands all Grassmann pairings, verifies every external Dirac equation and current-conservation equation, and obtains the exact derivatives `-40/3` and `+40/3` after stripping the color factor.

For a distinct algebraic control only, taking the full matrix to be `E=kappa T` gives the full bare-contact coefficient

$$
\frac{8\kappa\tau^2}{1+16\kappa\tau^4}.
$$

The script checks that rational identity. The actual gauge action fixes only the second-order coefficient `kappa=5/6` in this argument; its higher coefficients depend on its full kernels and reconstruction. The rational control is not an evaluation of those higher coefficients.

## 6. Why the full tree functional is the next quartic test

This subsection states an algebraic criterion for all four-point channels, rather than inferring a supersymmetry result from the one matching difference above.

Let `Phi` collect the free fields, let `K` be their quadratic kinetic operator, and let `G` be an internal propagator on the free gauge quotient. Work first at generic nonzero internal virtualities. Gauge directions can equivalently be handled by an internal gauge fixing; the cubic gauge Noether identity makes the internal gauge sources conserved when the external legs obey their free equations. All pairings and transposes in this subsection are graded, with the same left-fermion-derivative convention as the Majorana action.

In particular, the source-source pairing includes the fermion contraction sign. With source terms `a^T j_b + psi^T j_f`, a symmetric boson kinetic matrix `K_b`, and an antisymmetric Majorana kinetic matrix `K_f`, direct stationary elimination gives

$$
-\tfrac12 j_b^TK_b^{-1}j_b
+\tfrac12 j_f^TK_f^{-1}j_f
=-\tfrac12\langle j,Gj\rangle,
\quad
\langle j,Gj\rangle
=j_b^TK_b^{-1}j_b-j_f^TK_f^{-1}j_f.
$$

Thus the compact graded formula below must not be read as an ordinary unsigned sum of boson and fermion source pairings.

Write the linear symmetry as `delta_0 Phi=R_0 Phi` and the quadratic one as `delta_1 Phi=R_1(Phi)`. The quadratic and cubic action identities are

$$
KR_0+R_0^TK=0,\qquad
\delta_0S_3+\langle K\Phi,R_1(\Phi)\rangle=0.
$$

Differentiate the second identity before imposing any external equation:

$$
\delta_0S_3'
=-R_0^TS_3'-KR_1-(R_1')^TK\Phi.
$$

On free external legs the last term vanishes. The quartic amputated tree functional is

$$
\Gamma_4=S_4-\frac12\langle S_3',G S_3'\rangle.
$$

Its exchange variation gives

$$
\begin{aligned}
\delta_0\left[-\tfrac12\langle S_3',G S_3'\rangle\right]
&=\langle KR_1,G S_3'\rangle
+\langle R_0^TS_3',G S_3'\rangle\\
&=\delta_1S_3+\langle S_3',R_0G S_3'\rangle
=\delta_1S_3.
\end{aligned}
$$

The last equality uses `R_0G+G R_0^T=0` on the gauge quotient: the remaining source pairing is graded antisymmetric. Therefore

$$
\boxed{
\left.\delta_0\Gamma_4\right|_{K\Phi=0}
=\left.(\delta_0S_4+\delta_1S_3)\right|_{K\Phi=0}
}.
$$

The identity is initially an equality at generic internal momenta and then an equality of the resulting meromorphic vertex tensors. It does not require choosing a particular Cartan preimage for `delta_1`. It gives a direct next test of the quartic obstruction using the known vertices and propagators.

This is a necessary on-shell test. Its vanishing alone would not supply the
analytic off-shell equation factors at simultaneous characteristic
intersections needed to construct an exponentially local quartic completion.

One must evaluate `delta_0 Gamma_4` across the coupled channels to establish or refute quartic supersymmetry. A supersymmetric higher-derivative deformation can change a four-point continuum amplitude while preserving its Ward identities. Thus the nonzero matching derivative in §4 is not, by itself, a supersymmetry-breaking theorem.

## 7. Scope of the contact construction

The formula in §2 is a holomorphic **local momentum germ** for the four-gluino matching term. Both `E` and `J^{-1}` were used only near zero. No globally periodic holomorphic extension, fixed global Fourier coefficients, or all-order non-Abelian gauge completion of this germ has been constructed here. Those steps must not be inferred from the pole cancellation alone.

Adding this germ enforces the stated continuum four-gluino tree matching. It does not by itself establish the full quartic action Ward equation, interacting supersymmetry closure, or the quantum master equation. Its concrete use is to fix a nonzero, exactly normalized fourth-order target and to separate that target from the full quartic symmetry test in §6.
