# Independent review of the funded Wilson finite part

For the fixed bare family, the signed radial functions in the [finite-part calculation](funded_wilson_finite_part.md) extend smoothly. With $k=r\omega$, $p=r\tau e_0$, $\mu=r\lambda$ and $|\tau|\le1/4$, each shifted scaled momentum has length at least $3/4$. The source denominator divided by $r^2$ is
$$
x+\lambda^{20}(x+\lambda^2)^{-9},
\qquad x=r^{-2}\mathrm{stone}\bigl(r(\omega\pm\tau e_0)\bigr).
$$
Here $x$ has a common positive lower bound by the squared-sinc formula. Each unregulated one-leg vertex vanishes at the joint momentum origin and is real analytic, so division by $r$ extends by its directional derivative. In the two-leg regulator insertion, the ordered one-leg product has two factors of $r$, canceling the $r^{-2}$ in its coefficient. Differentiating twice in $\tau$ leaves the extracted $\lambda^{20}$ intact. The $\mu$-scaled inner ball allows $x=0$, where $x+(1+x)^{-9}=1$. Its continuous positive minimum on the compact scaled domain justifies differentiating the moving jets there, including the zero mode. [One-leg vertices](OctoberBareGhostVertex.lean) · [Two ordered insertions](OctoberBareTadpoleInsertions.lean) · [Vector regulator](OctoberBareVectorRegulator.lean)

The spherical change $\omega\mapsto-\omega$ gives $H(-r,\lambda)=H(r,\lambda)$ because the physical external second derivative has already been taken and the symbols depend on the regulator through even powers. The same substitution on the unit ball makes $I$ even. After division by $\lambda^{20}$, parity for $J$ extends to $\lambda=0$ by continuity. At $\lambda=0$, both tadpoles have vanishing $r^4$ boundary value. The angular average of the two bubble traces gives $H(0,0)=-G.\mathrm{slopeConstant}$. Thus the four integrals defining $c_0$ converge and the mixed subtraction has the uniform bound
$$
\int_\mu^1 C r^2(\mu/r)^{20}\frac{dr}{r}
= C(\mu^2-\mu^{20})/18.
$$
[Angular coefficients](OctoberDeterminantChannels.lean) · [Tadpole bounds](OctoberBareVectorTadpole.lean)

For $j=0,\ldots,10$ the $r^{2j}$ Taylor coefficient of $J$ contributes
$$
\mu^{2j}\int_\mu^1\lambda^{19-2j}J_{2j}(\lambda)\,d\lambda .
$$
At $j<10$ the lower tail after extension to zero is bounded by $C\mu^{20}/(20-2j)$. At $j=10$ subtraction of $J_{20}(0)$ makes the integrand bounded, leaving $\mu^{20}J_{20}(0)\log(1/\mu)$. The $r^{22}$ remainder integrates to at most $C\mu^{20}(1-\mu^2)/2$. This establishes the first *possible* higher logarithm. Determining whether its coefficient is nonzero requires evaluating $J_{20}(0)$. The signs of the $-H_{2j}(0)/(2j)$ terms come from the omitted massless interval $[0,\mu]$.

For the stated $h=2\pi/n\le\mu$ estimate, use local real lifts across the cube faces. The function $s(k)=\sqrt{\mathrm{stone}(k)+\mu^2}$ is 1-Lipschitz in Euclidean momentum, since it is the length of $(2\sin(k_i/2),\mu)$. Wherever the internal displacement is at most $h$ and the external displacement at most $2h$, the ratio of shifted to unshifted $s$ lies in $[1/4,4]$. Normalizing by the fixed center value of $s$, the two-leg and inverse factors are smooth functions on a compact set with positive scaled denominators. Unregulated one-leg factors divided by $s$ are bounded by their common zero and bounded first derivatives near the origin, and by compactness away from it. The four derivatives cost $Cs^{-6}$. Centered cells eliminate the first spatial derivative; exact parity is needed only at the sampled external nodes. For the evenized average the external error constant follows from
$$
\frac{1}{2h^2}\int_0^h\!\int_0^h(u+v)^2\,du\,dv=\frac7{12}h^2 .
$$
The bound on the fourth derivative is needed only on $[-2h,2h]$. The dyadic count in the calculation then gives the claimed $Ch^2/\mu^2$ error. [Finite parity](OctoberWilsonGridParity.lean) · [Stencil](OctoberEvenDifference.lean)

Exact color equality at finite $n$, followed by the fixed-$\mu$ grid limit, gives color equality of $\alpha(\mu)$ at every positive $\mu$. Successively extracting its coefficients gives common $c_0,c_2,\ldots,c_{18},J_{20}(0)$. Finiteness of the colors separately gives uniform derivative and remainder bounds. The matched-path award uses the same bare family, and the original measured readings are thereby shared. [Color equality](OctoberFundedColor.lean) · [Common bare family](OctoberWilsonGrid.lean)

On the funded schedule the regulator is $1/L$, $L=S.\mathrm{block}(s)$, and the finest side is $n=S.\mathrm{period}(k)\,S.\mathrm{denominator}(s)L$. The existing Lean bound already gives
$$
|M_{n,1/L}-\alpha(1/L)|\le D L^8/n^2
=D L^6e^{-2S.\mathrm{scale}(s)}/S.\mathrm{period}(k)^2 .
$$
For each fixed $N$, gentleness gives $(N+6)\log L\le S.\mathrm{scale}(s)$ eventually, so this error divided by $L^{-N}$ tends to zero uniformly in $k$. Transfer of the expansion to the funded run therefore also follows from the kernel-checked, weaker mesh bound. The signed radial extension, finite-part coefficients, first possible higher logarithm and sharper $h^2/\mu^2$ bound are analytic results. The cited Lean declarations establish the color identity, parity, original funded side and regulator, and finite-side bound. [Funded measurement](OctoberFundedPhysicalSlope.lean#L12-L20) · [Funded error](OctoberFundedQuadratic.lean#L43-L64) · [Gentle schedule](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Lattice/Scale.lean#L117-L130)
