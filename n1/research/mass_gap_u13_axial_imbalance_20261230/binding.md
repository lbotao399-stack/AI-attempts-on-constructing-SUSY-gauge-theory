# How the unmarked two-sign disk supplies the finite hypotheses

This is a written specialization of [the finite tests](criterion.md). It depends on the original fitted unmarked trajectory and the indicated actual absolute coefficient estimates. All bounds are for a fixed physical period with the same delayed onset conventions as the inputs. There is no uniform-in-period assertion.

## Original input

Use physical mass coordinates $z_+,z_-$, so the diagonal entries fed to [the ordered Pfaffian](original.md) are $a_N z_+,a_N z_-$. Keep the original reference and the same coefficient extraction throughout. The input is
$$
 \frac{Z[a_N z_+,a_N z_-]}{Z[0,0]}=
 \exp\{b_{20}z_+^2+b_{02}z_-^2+b_{11}z_+z_-+R(z_+,z_-)\}\,G(z_+,z_-).
                                                               \tag{7}
$$
Take $r_N=c_*/\beta_N$ with fixed $c_*>0$ after any fixed shrink. At $w=\max(|z_+|,|z_-|)\le r_N$ require
$$
 |R|\le C_R(w/r_N)^4,\qquad |G-1|\le C_G(w/r_N)^2.               \tag{8}
$$
The three quadratic coefficients may be arbitrary complex numbers. It is essential that the same coefficients appear at the probe and at the physical mass. They are determined by the source extraction.

[Source 62](../post100_actual_physical_source62_20261230/D01/U10-actual-two-sign-all-order-phase-curvature-from-pure-quadratic-raw-contact-bound-dec30.md) identifies the two-sign analytic problem. [Source 64, §§1–3](../post100_actual_physical_source64_20261230/U13/U10-actual-primary-signed-two-mass-family-polydisk-and-quadratic-scalar-source-binding-dec30.md) gives the signed extension under the original full Local and Connected all-arity premises and the fixed output bounds. Its two separate homogeneous columns, a common small total radius, total-degree scalar extraction and absolute coefficient sums are what is used here. In particular, if the higher scalar coefficients have absolute sum bounded at the radius, factoring $(w/r_N)^4$ gives the first estimate. The absence of odd total degree, $G(0,0)=1$ and the absolute residual bound give the second. A bounded analytic residual on the whole polydisk also suffices after a shrink, by applying the one-variable Taylor estimate to the radial line through each point. No off-diagonal estimate follows just by knowing the diagonal function.

Only the empty polynomial occurs in (7). The equality of that polynomial with the two occupied insertions uses the exterior-degree check in [Original](original.md). We use the original parity input for the order in (8). The finite implication requiring only the indicated pointwise evaluations does not need a mod-four index theorem. The hypotheses of the analytic input remain necessary for this specialization.

## Two radii in the same extraction

Let $R_*=\kappa/\beta_N$, $M=a_N R_*$ and $m=a_N\rho_N>0$. Write
$$
 u=(\rho_N/R_*)^2,\qquad
 A=R_*^2 b_{20},\quad B=R_*^2 b_{02}.
$$
Take $0<\kappa$ so small that $\phi^2\kappa/c_*<1$ and
$C_G(\phi^2\kappa/c_*)^2\le1/2$, with $\phi=e^h$. For $0<\rho_N\le R_*$, all the arguments at radii $\rho_N$ and $R_*$ in (2)–(3) lie inside the polydisk. At physical radius $\rho_N$ the two arguments are $(\rho_N e^z,\rho_N e^{-z})$ and their product is exactly $\rho_N^2$. The diagonal shares that product. Division of (7) by the positive diagonal gives
$$
 e^{-u\mathcal B(A,B,z)} F_m(z)=
 e^{R_z-R_0}\,\frac{G_z}{G_0}.
                                                               \tag{9}
$$
Here $R_0,G_0$ mean the diagonal at the *same radius*. The mixed scalar cancels identically. In [Local](WardImbalanceLocal.lean) the common exponential is allowed to contain the reference normalization and the full diagonal quadratic. This cancellation can be proved without choosing a logarithm of either ratio.

If both remainder moduli are bounded by $L$ and both residuals differ from one by at most $d\le1/2$, then
$$
 \left|e^{R_z-R_0}G_z/G_0\right|
    \le e^{2L}\frac{1+d}{1-d}\le e^{2L+4d}.
$$
See [Disk](WardImbalanceDisk.lean) for the precise complex division inequality. With $\xi=\phi^2\kappa/c_*$ we can take
$$
 E=2 C_R \xi^4 u^2+4 C_G \xi^2 u\le C u,\quad
 C=2 C_R \xi^4+4 C_G \xi^2 .
$$
The real tests at $M$ and all its phase tests have tolerance $C$. At $m$ the half-circle test for the converse has coefficients $uA,uB$ and tolerance $uC$. This supplies every bound needed in [the two directions](criterion.md).

A useful refinement follows if (8) comes from absolute coefficient sums. Write $G=1+G_2+O((w/r_N)^4)$, $G_2$ its homogeneous quadratic. Reducing the radius once, $G\,e^{-G_2}=1+O((w/r_N)^4)$ by the absolutely convergent exponential series. Add the **same** $G_2$ to the quadratic in (7) at both radii. This gives $E=O(u^2)$ at $m$. The coefficients then coincide with the actual degree-two coefficients of the normalized empty partition. The basic implication above already works with the original extraction and $E=O(u)$.

## Comparison with the physical target

If $\beta_N\rho_N\to0$ then $u\to0$. The fixed-list probability in the [main result](README.md) yields $\mathbb E_{\pi_m}\nu^2\le C' u$ eventually. Thus
$$
 \frac{a_N^2}{2m^2}\mathbb E_{\pi_m}\nu^2
        \le \frac{C'}{2\kappa^2}\beta_N^2 .
$$
This pays the **global** term in [source 39, equation (9)](../post100_actual_physical_source39_20261230/U13/U13-actual-smooth-spatial-axial-connected-quadratic-shell-pressure-source-dec30.md) under the stated conditions. The smooth far inverse squared Hilbert–Schmidt sum is then bounded at that scale. There is no inference for its near-diagonal fourth Schatten moment, matched high factor, source-weighted singular sector or the full uniform U08–U09 bound.

The [Skellam comparison](../post100_actual_physical_source64_20261230/U13/U10-actual-global-index-character-Skellam-approximation-unpaid-pure-quadratic-scalar-dec30.md) explains why the size of the quadratic can be visible in the index law. The finite proof here uses only four real evaluations and a finite set of phase evaluations with one common quadratic. In particular it never estimates $A-B$. If the true raw pure coefficients are separately nonnegative as in that comparison, (5) also bounds each raw coefficient in probe units after the $O(1)$ adjustment from $G_2$.
