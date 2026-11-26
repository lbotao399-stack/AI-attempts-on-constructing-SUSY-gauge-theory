# Color normalization and derivative checks for the Wilson octave and mesh

The October price in the chosen faithful representation of dimension $D=G.\mathrm{repDim}$ is $1-D^{-1}\operatorname{Re}\operatorname{tr}U$. For the source's anti-Hermitian color matrices $X,Y$ the physical metric and the adjoint trace are

$$
\langle X,Y\rangle=-D^{-1}\operatorname{Re}\operatorname{tr}(XY),\qquad
-\operatorname{tr}_{\mathrm{ad}}(\operatorname{ad}X\operatorname{ad}Y)
=G.\mathrm{casimir}\,\langle X,Y\rangle
$$

for a simple October group. In the defining representation of $SU(N)$ a unit color $B$ has $-\operatorname{tr}B^2=N$, $\operatorname{tr}B=0$. Acting on the complex matrices, $\operatorname{ad}B$ is left multiplication minus right multiplication. The scalar matrices lie in its kernel, hence

$$
-\operatorname{tr}_{\mathrm{ad}}(\operatorname{ad}B)^2
=-2N\operatorname{tr}(B^2)+2(\operatorname{tr}B)^2=2N^2.
$$

In particular October's $C_A$ equals eight for its defining $SU(2)$ and eighteen for defining $SU(3)$. The abstract formulas use the group with its selected representation and source-unit background color. [Color normalization](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/Colors.lean#L55-L77) · [Casimir and slope](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/Colors.lean#L178-L187) · [Unit-color adjoint trace](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L14-L27)

In logarithm coordinates the price is even by inversion, so its intrinsic third derivative vanishes for every representation. For example $B=i\,\mathrm{diag}(1,1,-2)/\sqrt2$ in defining $SU(3)$ has $\operatorname{tr}B^3=3i/\sqrt2$, whose real part is zero. The logarithm's quadratic Baker–Campbell–Hausdorff term contracted with the unit Hessian supplies just the bracket tensor in the cubic Wilson vertex. The zero-internal-momentum traced arch differentiates in a constant quantum link of one direction and color. That configuration is flat for every quantum amplitude, so its second background derivative uses the price Hessian at the identity for every amplitude. Intrinsic fourth-price tensors cannot enter this arch value. After dividing by the unregulated propagator and multiplying by $r^4$, the first angular lattice correction from the arch uses only this value. Its raw second derivative $-2C_A$ and weight $1/4$ give $-C_A/2$. These arguments justify the group dependence of the [$r^2$ coefficient](wilson_exact_octave.md) beyond the separate two-dimensional matrix test. [Price jet](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/OneLoop/WilsonVertices.lean#L165-L184) · [Arch calculation](exceptional_wilson_vertices.md)

At shell radius one put $f(s)=s+\epsilon s^{-9}$ and $D(s,y)=f[s,y]^2/(f(s)f(y))$, where $f[s,y]=(f(y)-f(s))/(y-s)$ with its continuous extension. Direct differentiation of the unshifted radial traces gives

$$
\left.\partial_\epsilon\left(\frac{f'''}{3f}+\frac{f''''}{18f}-D_y-\frac{D_{yy}}3\right)\right|_{s=y=1,\epsilon=0}=\frac{1640}{3},
\qquad \left.\partial_\epsilon(-4/f^2)\right|_{s=1,\epsilon=0}=8.
$$

The sum is $1664/3$. The octave integrals of $v^2$ and $v^{-20}$ against $dv/v$ from one to two are $3/2$ and $(1-2^{-20})/20$. With the angular lattice coefficient $-47/120$ the positive balance root therefore has $u^{22}=(6656/141)(1-2^{-20})$. The derivative at the root is $-22(47/80)u$, which is nonzero.

For the [leading mesh](funded_wilson_leading_mesh.md), interchanging the two momenta exchanges $s=|u|^2$ and $y=|u+te_0|^2$. The symmetrized scalar bracket is exactly $(g'(y)-g'(s))/(y-s)$ with $g=\log f$. The coefficient of $t^4$ in this bracket times $48u_1^2$, averaged using $\langle u_1^2u_0^4\rangle=s^3/64$, is $2s g^{(4)}+s^2 g^{(5)}+s^3g^{(6)}/10$. Against $s\,ds$ the integrated result is $(-4+6-24/10)g'(0)=16/5$ for $f(s)=s+(1+s)^{-9}$. The fourth derivative of the spin part is $-24(2ww'+sww'')$ after angular averaging, where $w=1/f$. Its radial integral equals $24\int_0^\infty s^2(w')^2 ds$. The centered periodic-cell second-order correction integrates to zero through $\int\Delta Q=0$, and the remaining quadrature and external-stencil errors are bounded by $C(h/\mu)^4$. The factor $(2^4-2)/4!=7/12$ and spherical measure $s\,ds/(16\pi^2)$ give the displayed positive coefficient with $C_A=G.\mathrm{casimir}$. Both calculations concern the fixed bare stationary determinant and the source's unit color.
