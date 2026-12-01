# A finite stationary algorithm with certified Craig multipliers and Ward errors

This closes an algorithmic gap in [the full-mode stationary theorem](nonconstant_stationary_control.md): its Picard map calls an infinite Fourier inverse. Here every proposed field and tangent is computed in a finite space. The original Fourier momenta, Craig bump, physical Euler equations, coupling, color metric and Gaussian precisions `6,2` remain unchanged. Numerical coefficients are used only to propose a lift; its error is bounded against the original operators.

The physical small-field domain and the zeroth/first Fourier exterior-coefficient norms are those of the preceding theorem. The second norm below is the same coefficient sum with weight `(1+|p|_2)^2`. These are auxiliary estimates, not field redefinitions. Ghosts and antifields are zero in this theorem. The actual Feynman gauge-fixing Ward contribution is retained. A full BV response theorem remains separate.

**Results.** The finite algorithm has a proved terminating accuracy schedule for fields and full Euler residuals on the original coarse ball; generic response convergence holds on the half-radius coarse ball. The explicit errors include Fourier truncation, iteration, the Craig multipliers and the irrational momentum coefficients. Its exact two-step replay on periods `(4,1,1,1)` uses the actual bump and a nonconstant non-Abelian configuration. It certifies field error below `10^-6`, stationary-action density error below `4*10^-12`, amplitude-weighted response error below `10^-6`, and the Ward remainder after retaining the gauge-fixing term below `10^-7`. A strictly nonzero omitted alias is checked.

## 1. A finite Fourier space that preserves reality

For an integer `R>=1`, let `Pi_R` retain the modes

$$
|p_\mu|\le(2R+1)\pi\quad\text{for every }\mu.
\tag{1.1}
$$

The periods are positive integers. Membership in this finite set is the rational comparison `|2 n_mu/L_mu|<=2R+1`, so no uncertain value of pi enters the projection. It is invariant under `p -> -p`, including momenta on Brillouin-zone faces. Every coarse fiber retains its physical image. It also retains all aliases `max |l_mu|<=R`; on a zone face it may retain an extra endpoint alias.

Use the original block restricted to this space, `B_R=B Pi_R`, and the finite free operators

$$
H_{0,R}=
\begin{pmatrix}
-\Delta+6B_R^\dagger B_R&0\\
0&\not\partial+2B_R^\dagger B_R
\end{pmatrix},
\qquad J_R=\Pi_RJ.
\tag{1.2}
$$

All products in `N` are formed at their full integer Fourier labels and only then projected. In particular a cubic product needs the finite support three times as wide as (1.1); it is not folded into the retained box.

The preceding Schur inverse proof remains valid after removing any high aliases: the physical multiplier has the same lower bound, while all nonnegative alias majorants only decrease. Thus

$$
\|H_{0,R}^{-1}\|_{0\to1}\le40.
\tag{1.3}
$$

There is therefore a unique finite stationary field in the same ball,

$$
H_{0,R}\phi_R+\Pi_RN(\phi_R)=J_Rv,
\qquad
\|v\|_0\le\frac1{1228800},\quad
\|\phi_R\|_1\le r=\frac1{2560}.
\tag{1.4}
$$

This is a finite polynomial system. The full continuum equation is recovered only after adding its omitted residual, which is estimated next.

## 2. Explicit regularity and the Galerkin error

For the one-dimensional sinc and every real `k`, the square-sum identity used in the preceding theorem also gives

$$
\begin{aligned}
\sum_{l\in\mathbb Z}|k+2\pi l|
 \left|\frac{2\sin((k+2\pi l)/2)}{k+2\pi l}\right|^3
&=|2\sin(k/2)|^3
  \sum_{l\in\mathbb Z}\frac1{(k+2\pi l)^2}\\
&=2|\sin(k/2)|\le2.
\end{aligned}
\tag{2.1}
$$

At multiples of `2 pi` the identity is understood by continuity; both sides are zero. Since `|beta_hat|<=1`, the four product sums imply

$$
\sum_l(1+|k+2\pi l|_2)|\widehat\rho(k+2\pi l)|
\le1+\sum_{\mu=1}^4 2|\sin(k_\mu/2)|\le9.
\tag{2.2}
$$

Hence `||B^dagger||_{0->1}<=9`, without any unknown bump-derivative constant.

For the boson Schur formulas, the physical inverse times `(1+|k|)^2` is at most `10`, the high free inverse has bound `16/9`, and the blocked value has bound `11/9`. Consequently

$$
\|(-\Delta+6P)^{-1}\|_{0\to2}
\le10+\frac{16}{9}+6\frac{16}{9}\frac{11}{9}
=\frac{670}{27}<25.
\tag{2.3}
$$

For the spinor, the physical inverse times `(1+|k|)^2` is at most `27`. For `|k|<=2` use the earlier inverse bound `3`; for `2<=|k|<=2 pi<8`, use `(1+|k|)^2/(|k|-1)<=15`. The weighted high free inverse from norm one to norm two has Hilbert bound `4/3`. Its block correction is bounded using (2.2). Returning to component coefficient norms gives

$$
\| (\not\partial+2P)^{-1}\|_{1\to2}
\le2\left(27+\frac43+2\frac43\,9\frac{10}{3}\right)
=\frac{650}{3}<217.
\tag{2.4}
$$

The same inequalities hold for the finite operators (1.2). At any stationary field (1.4), the gauge source and force belong to norm zero, while the spinor source and the product `a psi` belong to norm one. Equations (2.2)--(2.4) give

$$
\begin{aligned}
\|a_R\|_2+\|\psi_R\|_2
&\le25\left(\frac6{1228800}+8r^2+r^3\right)
 +217\left(\frac{18}{1228800}+\frac{r^2}{4}\right)\\
&<\frac1{256}.
\end{aligned}
\tag{2.5}
$$

For the spinor product, `||a||_1 ||psi||_1<=r^2/4`. This regularity is also valid for the infinite stationary field: its equation first gives two derivatives to the gauge field, while the bounded first-norm product gives two derivatives to the spinor.

The nonlinear Euler terms then satisfy

$$
\|N(\phi_R)\|_1
\le\frac{8r}{256}+2r^2+r^3.
\tag{2.6}
$$

The differentiated gauge products contribute `8||a||_1||a||_2`, the cubic gauge term contributes `||a||_1^3`, and the current and spinor product contribute at most `2||psi||_1^2+||a||_1||psi||_1<=2r^2`.

Outside (1.1), `1+|p|_2>6R+4`. The omitted block tail is at most `16/[27(2R-1)^2]`, by the actual Craig sinc estimate in the preceding theorem. Therefore the complete residual of the finite stationary field obeys

$$
\|H_0\phi_R+N(\phi_R)-Jv\|_0
\le
\frac{96(r+1/1228800)}{27(2R-1)^2}
+\frac{8r/256+2r^2+r^3}{6R+4}.
\tag{2.7}
$$

The factor `96` is `6*16`, retaining the original largest Gaussian precision. The full stationary inverse bound `60` now proves

$$
\boxed{
\|\phi_R-\phi(v)\|_1
\le60\left[
\frac{96(r+1/1228800)}{27(2R-1)^2}
+\frac{8r/256+2r^2+r^3}{6R+4}\right].}
\tag{2.8}
$$

For exact multipliers this quantity is below `10^-6` at `R=256`. Finite iteration and coefficient errors must still be added; this numerical comparison does not omit them from the actual algorithm below.

## 3. The original Craig bump is effectively computable

[Craig, Appendix A.1, Eq. (137)](https://arxiv.org/html/2610.09093v1#A1.SS1) fixes the bump, rather than leaving an arbitrary smooth function:

$$
\beta(t)=C_\beta\exp[-1/(1/64-t^2)]\quad(|t|<1/8),
\qquad \beta(t)=0\quad(|t|\ge1/8),\qquad \int\beta=1.
\tag{3.1}
$$

The following is only an exact factorization for integration. Cancel the common `exp(-64)` in numerator and denominator:

$$
\widehat\beta(p)=
\frac{\displaystyle\int_0^{1/8}
 e^{-4096t^2/(1-64t^2)}\cos(pt)\,dt}
{\displaystyle\int_0^{1/8}
 e^{-4096t^2/(1-64t^2)}\,dt}.
\tag{3.2}
$$

This preserves `C_beta` exactly. On `|t|<=1/128`, the exponent magnitude is at most `64/255`; `e^{-x}>=1-x` gives

$$
\int_{-1/8}^{1/8}e^{-4096t^2/(1-64t^2)}\,dt
\ge\frac{191}{16320}>\frac1{128}.
\tag{3.3}
$$

Thus the half-integral denominator exceeds `1/256`.

For reproducible integration bounds, write `u=1/(1/64-t^2)-64` only in this derivative calculation. It is nonnegative, and the factor in (3.2) is `e^{-u}`. Its second derivative is

$$
e^{-u}\left(-8192+15616u+750u^2+\frac{95}{8}u^3+\frac1{16}u^4\right).
\tag{3.4}
$$

Its fourth derivative is `e^{-u}` times

$$
195035136-718700544u+162477568u^2+19526664u^3
+\frac{1668075}{2}u^4+\frac{587533}{32}u^5
+\frac{14361}{64}u^6+\frac{93}{64}u^7+\frac1{256}u^8.
\tag{3.5}
$$

For each nonnegative integer `j`, `u^j e^{-u}<=j!` follows from the positive exponential series. Expanding the first and third derivatives and using `2|t|<=1/4` gives the following global bounds on derivatives of orders one through four:

$$
\frac{2113}{2},\qquad \frac{101523}{4},\qquad
\frac{162687953}{4},\qquad\frac{5512959965}{4}.
\tag{3.6}
$$

The replay checks all polynomial coefficients and these rational sums. For the numerator integrand of (3.2), the fourth derivative is bounded by

$$
\frac{5512959965}{4}
+4|p|\frac{162687953}{4}
+6p^2\frac{101523}{4}
+4|p|^3\frac{2113}{2}+p^4.
\tag{3.7}
$$

Composite Simpson integration on `[0,1/8]` with an even number `m` of equal panels has absolute error at most the applicable fourth-derivative bound divided by `180*8^5*m^4`. Numerator and denominator are enclosed separately, with positive denominator lower endpoint before division.

All elementary evaluations use rational Taylor bounds. Large sine and cosine arguments are halved and then recovered by the exact double-angle formulas. Negative exponentials use the same scaling-and-squaring method; for large nonnegative argument `x`, `e^{-x}<=2^{-floor(x)}` supplies a certified cutoff. Pi is enclosed by

$$
\pi=16\arctan(1/5)-4\arctan(1/239),
\tag{3.8}
$$

with alternating rational series and their next-term bounds. Every interval operation rounds outward on a dyadic grid. The code exposes the arithmetic precision and integration mesh. For a requested multiplier tolerance, first choose an even mesh so the explicit Simpson remainders consume only a fixed proper fraction of the tolerance after division by the denominator lower bound. At that fixed finite mesh, increase the arithmetic precision, Machin length and Taylor lengths until the remaining elementary-evaluation interval widths meet the budget. The denominator lower bound prevents singular interval division. This nested procedure terminates at every fixed finite list of Fourier momenta; it does not rely on increasing the mesh and bit count at an unspecified common rate.

The final multiplier is exactly

$$
\widehat\rho(p)=\prod_{\mu=1}^4
 \left(\frac{2\sin(p_\mu/2)}{p_\mu}\right)^3
 \widehat\beta(p_\mu).
\tag{3.9}
$$

At zero use the value one. At a nonzero reciprocal integer multiple of `2 pi`, the sinc vanishes exactly. No chosen substitute bump, unnormalized density or floating-point quadrature is used.

## 4. Finite rational Picard iteration and half-ball response convergence

Choose rational midpoints of the certified multipliers and of pi. Denote the resulting finite block, free operator and nonlinear polynomial by `B_tilde`, `H_tilde` and `N_tilde` in this section only. They are coefficients of a computational proposal, not a replacement physical action.

For each coarse fiber, sum the absolute multiplier-error bounds over its retained aliases. Let their maximum be `epsilon`; it bounds both `B_R-B_tilde` and the adjoint difference in norm zero. Then

$$
\|B_R^\dagger B_R-\widetilde B^\dagger\widetilde B\|_{0\to0}
\le2\epsilon+\epsilon^2.
\tag{4.1}
$$

Let `d_pi` be the certified absolute error of the chosen rational pi. A sufficient computable upper bound for `||H_tilde-H_{0,R}||_{1->0}` is

$$
6(2\epsilon+\epsilon^2)
+4(2R+1)^2d_\pi(2|\widetilde\pi|+d_\pi)
+4(2R+1)d_\pi.
\tag{4.2}
$$

The last two terms bound all four Laplacian and Clifford derivative coefficients. Require (4.2) to be at most `1/400`, `epsilon<=1/100`, and `|pi_tilde/pi-1|<=1/100`. The free inverse bound is then

$$
\|\widetilde H^{-1}\|_{0\to1}
\le\frac{40}{1-40/400}=\frac{400}{9}<45.
\tag{4.3}
$$

The derivative-containing terms of `N` are linear in pi; the other terms are unchanged. Consequently

$$
\|\widetilde N\|_0\le\frac{101}{100}(8r^2+r^3),
\qquad
\|d\widetilde N\|_{1\to0}\le\frac{101}{100}(16r+3r^2).
\tag{4.4}
$$

The finite rational iteration starts at zero and is

$$
\widetilde\phi_{R,n+1}
=\widetilde H^{-1}
 \left(\widetilde Jv-\Pi_R\widetilde N(\widetilde\phi_{R,n})\right).
\tag{4.5}
$$

For every fixed iteration count, (4.5) is a rational-coefficient polynomial in the coarse coefficient variables (with the original fixed complex and exterior basis). It can be stored symbolically without receiving point values. Exact point evaluation uses rational coarse coefficients; arbitrary-precision point evaluation uses computable coefficients with certified rational enclosures and retains their propagated errors. No claim of an effective evaluation on unspecified noncomputable real inputs is made. The matrix inversions and polynomial products are finite rational operations. They can be executed with arbitrarily large integers, or replaced by certified interval solves whose additional residual is retained. No infinite inverse occurs.

The cutoff, coefficient enclosures and iteration count are chosen by a uniform schedule for the whole prescribed coarse ball and are then frozen while coarse data vary. All derivatives below differentiate this fixed polynomial map. A pointwise adaptive stopping decision can still certify a candidate's residual, but differentiating its discontinuous choice of program is not part of the response or Ward theorem.

The explicit inequalities

$$
45\frac{101}{100}(16r+3r^2)<\frac13,
\qquad45\cdot6\frac{101}{100}<300,
\qquad45\frac{101}{100}(8r^2+r^3)<\frac r4
\tag{4.6}
$$

give an invariant ball: the linear image is at most `300/1228800=5r/8`, so the sum is below `7r/8`. The iteration is a contraction. Its tail is at most `r*3^{-n}`, and differentiation of every finite step gives

$$
\boxed{\|d\widetilde\phi_{R,n}\|_{0\to1}\le450.}
\tag{4.7}
$$

Thus the proposal is a differentiable map of coarse data, including its nilpotent coefficient variables. Rounding the final field without controlling its derivative is not used in this statement.

For completeness, the difference between the exact finite fixed point and the fixed point with these rational coefficients is at most `60` times

$$
\|\widetilde H-H_{0,R}\|_{1\to0}r
+|\widetilde\pi/\pi-1|(8r^2+r^3)
+6\epsilon/1228800.
\tag{4.8}
$$

Equations (2.8), (4.8) and the iteration tail give a uniform field-error bound. Full-residual stopping also terminates. A retained mode has `|p|_2<=2(2R+1)pi`. On fields supported in (1.1), the full boson operator has norm `1->0` at most `2(2R+1)pi+6`, and the full spinor operator has norm at most `2+2=4`. The term `B^dagger B` here includes its outside aliases. Subtract the full Euler residual of the exact finite fixed point and use (2.7), (4.8), and the mean-value bound `16r+3r^2` for `N`. This gives

$$
\begin{aligned}
&\|H_0\widetilde\phi_{R,n}+N(\widetilde\phi_{R,n})-Jv\|_0\\
&\le \frac{96(r+1/1228800)}{27(2R-1)^2}
 +\frac{8r/256+2r^2+r^3}{6R+4}\\
&\quad+\bigl[2(2R+1)\pi+6+16r+3r^2\bigr]\left\{
60\left[\|\widetilde H-H_{0,R}\|_{1\to0}r
+|\widetilde\pi/\pi-1|(8r^2+r^3)
+\frac{6\epsilon}{1228800}\right]+r3^{-n}\right\}.
\end{aligned}
\tag{4.9}
$$

For a prescribed positive rational residual tolerance, first choose `R` so the first line on the right of (4.9) is less than one quarter of that tolerance. Then choose coefficient precision and quadrature mesh so the coefficient-error contribution, including its factor growing with `R`, is less than one quarter. Finally choose the iteration count for the same bound on the iteration contribution. The remaining quarter accommodates outward evaluation of the finite residual. Each choice terminates: the two tails tend to zero, the finite coefficient enclosures shrink to zero by Section 3, and `3^{-n}` tends to zero. The code's `residual_accuracy_schedule` constructs rational cutoff, coefficient and iteration budgets using `pi<4`; the actual finite multiplier enclosure is refined until its prescribed budget is attained. Computing the complete finite residual and (5.1) with these enclosures gives the same terminating certificate. For any fixed finite cutoff, all polynomial coefficients and their evaluation can be enclosed to an arbitrarily small additional error. This proves both field-error and full-residual stopping, without an efficient-complexity claim.

On the smaller coarse ball of radius `1/2457600`, the uniform field-error bound multiplied by `2457600` bounds the derivative error. Indeed both finite and infinite maps are holomorphic on the full complex coefficient ball of radius `1/1228800`. Cauchy's formula on a coarse unit-direction disk of radius `1/2457600` gives this bound. Applying the same formula to the full Euler residual map gives `2457600` times (4.9) as a bound on the induced tangent residual. Thus the full residual and generic tangent residual can both meet any prescribed positive rational tolerance under one frozen finite schedule. These response convergence statements are on the half-radius ball; the field and full-residual convergence statements hold on the original ball. The estimate is independent of the finite exterior-algebra dimension because all previous coefficient norms are submultiplicative with constant one.

## 5. A posteriori full residual, action and Ward certificates

For any proposed field in the original ball, form its complete continuum Euler polynomial and its complete tangent polynomial at their full Fourier supports. Its finite part uses the certified coefficients. Include their enclosure error. Outside the retained block range, add

$$
\frac{16}{27(2R-1)^2}
\left(6\|v_A-B\widetilde a\|_0
      +2\|v_\chi-B\widetilde\psi\|_0\right).
\tag{5.1}
$$

The block values in (5.1) are also enclosed by the finite multiplier calculation. Nothing in the nonlinear polynomial is discarded before this residual is formed.

Computable coarse input is treated with the same precision accounting. If a rational center is within `delta` of the actual coarse data in norm zero, its residual evaluated against the actual data gains at most `6*delta`, since `||J||_{0->0}<=6`. The center can be kept inside the prescribed ball by rational inward scaling using a certified upper norm bound. A coarse-direction enclosure of width `delta` likewise contributes at most `6*delta` to its tangent residual. Alternatively, interval evaluation encloses the fixed polynomial map and its polynomial derivative directly on the input enclosure. At a fixed finite program these widths tend to zero as the input enclosure is refined. Thus input evaluation error is included in the stopping budget, not silently treated as zero.

If the resulting full residual bound is `eta`, the original stationary inverse gives

$$
\boxed{\|\widetilde\phi-\phi(v)\|_1\le60\eta,\qquad
\frac{g^2\|\widetilde S-S_{\rm lat}\|}
{|\Lambda|\langle T_0,T_0\rangle}\le4(60\eta)^2.}
\tag{5.2}
$$

For a specified coarse direction, differentiate the finite map exactly. Enclose the full linear-response residual
`(H_0+dN(tilde phi)) d tilde phi-J`, including the differentiated version of (5.1). If its norm is at most `eta_tan`, then

$$
\|d\widetilde\phi-d\phi\|
\le60\eta_{\rm tan}
+60(16+6r)(60\eta)\,360\,\|\text{coarse direction}\|_0.
\tag{5.3}
$$

This follows by subtracting the exact response equation at `phi`, applying the inverse at `tilde phi`, and using the actual second derivative bound `16+6r`. It is a certificate in each direction, or in all directions after taking the induced finite column norm. The amplitude-weighted direction in the replay has coarse norm `3*10^-9`.

Let the coarse physical variation be the original `B R(tilde phi)`. The exact residual identity and (4.7) give

$$
\boxed{
\frac{\left\|g^2\widetilde\delta\widetilde S
-\int\langle\partial\cdot\widetilde a,
                  \partial\cdot R_A(\widetilde\phi)\rangle\right\|}
{|\Lambda|\langle T_0,T_0\rangle\|\xi\|}
\le451(4r+r^2/2)\eta.}
\tag{5.4}
$$

The gauge-fixing integral is part of the identity. Its difference from the corresponding stationary integral is at most `2r ||tilde phi-phi||_1` in these units. In particular the total physical Ward response converges to the actual stationary physical response. Neither that response nor its gauge-fixing contribution has been declared zero. For a full BV master-error certificate the additional ghost, antifield and rigid-ghost response estimates are still required.

## 6. Actual finite nonlinear replay

The code uses periods `(4,1,1,1)`, `R=1`, and thus the thirteen fine labels `n=-6,...,6` in the nonconstant coordinate. Nonzero modes in the other three coordinates have an exactly vanishing sinc block factor; the displayed fields form an invariant one-coordinate sector. The three coarse fields are

$$
(v_A)_2=10^{-9}\cos(\pi x^1/2)T_0,\qquad
(v_A)_3=10^{-9}\cos(\pi x^1/2)T_1,\qquad
v_\chi=10^{-9}\cos(\pi x^1/2)e_1T_1\eta.
\tag{6.1}
$$

The last eta is the existing odd exterior generator, not the residual norm. Their total coarse coefficient norm is `3*10^-9`. The gamma matrices and color-major spin order are imported unchanged from the existing nonconstant replay.

The actual bump is integrated with 512 Simpson panels and outward rational elementary enclosures. Two exact rational Picard steps retain nonzero cubic gauge and quadratic gluino coefficients. The field remains polynomial in its common amplitude, so the amplitude-weighted tangent is differentiated exactly. The full Euler products are evaluated before any projection. Both the finite momentum errors from pi and the multiplier errors are included in (5.2)--(5.4).

The actual alias `n=7` is outside the solver box. Its sinc factor is strictly negative and its beta factor is strictly positive, since

$$
\widehat\beta(7\pi/2)\ge1-\frac{(7\pi/2)^2}{128}>0.
\tag{6.2}
$$

The enclosed nonzero coarse Gaussian displacement supplies a positive lower bound on the magnitude of its block residual. The much smaller full nonlinear Euler coefficient and coefficient-enclosure error are subtracted before asserting that this lower bound remains positive. This is a negative control using an actual omitted mode, not a hypothetical projection counterexample.

The replay proves all stated target inequalities using exact rational comparisons. It computes a finite candidate and certifies its distance to the infinite stationary field; it does not claim a numerical evaluation of every coefficient of that infinite field. [Runnable certificate](stationary_ward_convergence.py)
