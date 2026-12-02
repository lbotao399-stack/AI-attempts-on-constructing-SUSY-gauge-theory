# A small full repair matrix need not give a small current cofactor

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `/root/halo_signed_comparison`. This is an exact placement diagnostic for the everywhere-positive smooth repair in `complete_source_repair.md`, equation (5). It uses actual periodic SU(2) link configurations, their complete original clover current, their full Wilson Pfaffian, and both antiperiodic temporal images. It does not assert that these configurations have a prescribed integrated probability. The threshold-supported repair of equation (7) vanishes on the eventual fixture and avoids this particular obstruction.

## 1. An actual periodic uniform-flux configuration

Take an integer `s` divisible by six and set `N=s^2>=2^31`. In the original generator convention `T_3=-i sigma_3/2`, choose the angle

\[
\theta=\frac{4\pi}{s}.
\tag{1}
\]

On the periodic four-dimensional lattice use the original links

\[
\begin{aligned}
U_2(x)&=\exp(\theta x_1T_3),\\
U_1(x)&=\begin{cases}
\exp(-\theta N x_2T_3),&x_1=N-1,\\
I,&x_1\ne N-1,
\end{cases}\\
U_0(x)&=U_3(x)=I.
\end{aligned}
\tag{2}
\]

Every positively oriented `(1,2)` plaquette equals `exp(theta T_3)`, including the corner plaquette: `theta N^2=4 pi s^3`, so the extra corner factor is the identity. Every other plane is the identity. All four clover leaves therefore give the exact original curvature

\[
F_{12}=2\sin(\theta/2)T_3,
\qquad F_{\mu\nu}=0\quad\text{in every other plane}.
\tag{3}
\]

The complete original current evaluated on (2) consequently has only its neutral-color magnetic coefficient. This is the actual current on this configuration, with no field or source removed. The spatial sum couples to zero spatial momentum. The neutral adjoint transport is exactly free, including the original antiperiodic temporal seam. All charged colors remain in the original full Pfaffian.

The fundamental plaquette chord is at most `2 pi/s<1/240` in the stated range. The pinned original heavy admissibility theorem therefore makes the entire Wilson matrix invertible. Its nonzero full oriented Pfaffian is the same factor in each cofactor compared below. No positivity of that fixed-field Pfaffian is needed.

The radius-six smooth curvature sum in this uniform configuration is constant. The exact count 2128 from the companion proof gives the constant repair

\[
V=vI,\qquad
v=7660800\left(1-\frac1{\sqrt3}\right)
       \sin^2\left(\frac{2\pi}{s}\right).
\tag{4}
\]

The following inequalities are exact:

\[
0<v<\frac{306432000}{N}<\frac14,
\qquad
Nv>7660800\cdot\frac25\cdot16>100.
\tag{5}
\]

The upper bound uses `pi^2<10`. The lower bound uses `1-1/sqrt(3)>2/5` and `sin(2 pi/s)>=4/s` for `s>=4`. The full admissibility bound gives

\[
\|L\|
=\left\|v(D_W^\dagger D_W+vI)^{-1}\right\|
\le\frac{v}{1-\sqrt3/2+v}<8v.
\tag{6}
\]

Thus the norm of the entire original spin-color-space matrix `L` tends to zero along this family. This statement includes the charged colors, rather than estimating only the neutral part.

## 2. The complete two-source coefficient retains its original pole

On the zero-spatial-momentum neutral current coefficient the original full spinor symbol is

\[
D_W(p_0)=\left(\tfrac12-\cos p_0\right)I+i\gamma_0\sin p_0,
\qquad
D_W(p_0)^\dagger D_W(p_0)=\left(\tfrac54-\cos p_0\right)I.
\tag{7}
\]

Consequently, on this coefficient only, `L(p_0)=v/(5/4-cos p_0+v)`. Its value at the original fermion pole `cos p_0=5/4` is one, despite its small norm on real momenta. The complete skew covariance split of the companion proof gives the exact scalar partial fraction

\[
\frac{v^2}{(\frac54-\cos p_0)(\frac54-\cos p_0+v)^2}
=\frac1{\frac54-\cos p_0}
 -\frac1{\frac54-\cos p_0+v}
 -\frac{v}{(\frac54-\cos p_0+v)^2}.
\tag{8}
\]

The unchanged numerator `D_W^dagger` and the original fixed charge-conjugation factor multiply every term. Thus no large-separation bound can treat the all-row `L` term as merely its real-momentum norm squared times the original separated covariance.

To check this directly with both temporal images, let `E_v=arcosh(5/4+v)`. The exact scalar antiperiodic inverse for `0<t<N` is

\[
\frac{e^{-E_vt}-e^{-E_v(N-t)}}
{\sinh E_v(1+e^{-NE_v})}.
\tag{9}
\]

Apply the original `D_W^dagger` numerator, retaining all four output spinor rows. Denote the resulting matrix, before its common fixed charge-conjugation factor, by `C_v(t)`. It is exactly

\[
C_v(t)=
\frac{
\left[\frac{-3/4-v}{\sinh E_v}I+\gamma_0\right]e^{-E_vt}
-\left[\frac{-3/4-v}{\sinh E_v}I-\gamma_0\right]e^{-E_v(N-t)}
}{1+e^{-NE_v}}.
\tag{10}
\]

In particular `E_0=log 2`, and the original covariance is

\[
C_0(t)=
\frac{(\gamma_0-I)2^{-t}+(\gamma_0+I)2^{-(N-t)}}{1+2^{-N}}.
\tag{11}
\]

Equations (8)-(10) identify the retained `L`-cofactor matrix as

\[
C_0(t)-C_v(t)+v\partial_v C_v(t),
\tag{12}
\]

and the full repaired contact as `C_v(t)-v partial_v C_v(t)`. Both images, including their thermal denominator and its derivative, occur in these expressions.

## 3. An exact quantitative current-relative lower bound

Use the Hilbert--Schmidt norm on the complete four-output spinor matrix. The original identities `tr gamma_0=0` and `gamma_0^2=I` give

\[
\|C_0(t)\|_2^2
=\frac{8(2^{-2t}+2^{-2(N-t)})}{(1+2^{-N})^2}
\ge2^{-2t}.
\tag{13}
\]

For `0<v<=1/4`, the exact elementary bounds are

\[
\frac34\le\sinh E_v<\frac98,
\qquad \partial_vE_v\le\frac43,
\qquad E_v-\log2\ge\frac89v.
\tag{14}
\]

Each spin coefficient in square brackets in (10) has norm at most `14/3`. The derivative of its scalar coefficient is exactly

\[
\partial_v\left(\frac{-3/4-v}{\sinh E_v}\right)
=\frac{1-\frac12\cosh E_v}{\sinh^3 E_v}
\le\frac89.
\tag{15}
\]

For `t=N/3`, both exponential arguments in (10) are at least `E_v t`. Triangle inequalities, including the derivative of the denominator, now give

\[
\|C_v(t)\|_2\le10e^{-E_vt},
\qquad
\|\partial_vC_v(t)\|_2\le16N e^{-E_vt}.
\tag{16}
\]

For the second constant, the coefficient derivatives cost `32/9`, the derivatives of the two exponentials cost at most `56N/9`, and the differentiated denominator costs at most `56N/9`, since `e^{-NE_v}<=1/2`. Their sum is at most `16N` for `N>=1`.

Combining (12)-(16) yields the explicit comparison

\[
\boxed{
\frac{\|C_0(t)-C_v(t)+v\partial_vC_v(t)\|_2}{\|C_0(t)\|_2}
\ge1-(10+16Nv)e^{-8Nv/27}.
}
\tag{17}
\]

For `Nv>=100`, the subtracted expression decreases as `Nv` increases. At one hundred it is less than `1610/2^29<1/2`, because `800/27>29` and `e>2`. Thus the ratio in (17) is strictly greater than one half on every configuration (2) in the stated range.

The actual full clover contributes the same nonzero scalar and the same full Clifford isometries to numerator and denominator. The complete spatial sum and full charged-color Pfaffian likewise contribute common factors. Equation (17) is therefore a statement about the original complete separated current cofactor on these actual link configurations. It is not obtained by replacing the full theory with a neutral free theory.

## 4. Exact scope

Equations (6) and (17) rule out a uniform inference from the small full-space norm of `L`, or the small everywhere-positive curvature repair, to a comparably small correction relative to the original current at `t=N/3`. The original fermion pole survives in the retained full source coefficient. Its suppression in the repaired contact accumulates over the long temporal arc.

For the repair with a smooth threshold, `M` tends to zero uniformly on (2); eventually `M<=tau/2`, so that repair is exactly zero and this fixture has no surviving repaired-source term. The present calculation therefore does not rule out a comparison using rare localized curvature defects. Such a comparison still has to establish the signed source-weighted prevalence and the exact transport of every reconstructed source and contact to the original positive current cut.

No result here supplies the integrated inequality `P_N(-1/2,4 log N)<0`. The estimates hold at the requested coupling, since all are identities and bounds at fixed original links; they do not control the integration of those links.

## Sources and verification

The physical action, adjoint transport, clover and source conventions are pinned in the companion proof. Its original heavy admissibility source certifies the full invertibility used above. `verify_complete_source_repair.py` checks the exact scalar constants, the four-dimensional neighborhood count, and the complete Berezin reconstruction which identifies the `L`-cofactor. It also checks the partial fraction and spin coefficient derivative symbolically, all periodic flux plaquettes including the corner, and the complete rational two-image comparison at `exp(E_v)=9/4`, `v=7/72`, `N=1080`, `t=360`, retaining the derivative of the thermal denominator. The displayed Fourier inversion, derivatives, and both-image estimates are the all-period analytic proof. No numerical asymptotic estimate, physical truncation, or gauge quadrature is used.
