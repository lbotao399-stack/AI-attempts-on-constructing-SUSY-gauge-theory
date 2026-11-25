# The October one-loop Wilson determinant

For a simple gauge group $G$, let $G.\mathrm{casimir}$ be the adjoint Casimir in the October trace normalization. In the published transverse test the external momentum is along coordinate $0$ and the field is polarized along coordinate $1$. Write $k_0,k_1$ for those components of the internal Euclidean momentum $k\ne0$. At external momentum $t$ the translated propagator denominator is $|k|^2+2k_0t+t^2$. Taking the color trace of the two Wilson vertices gives the ghost and vector bubble traces, respectively,

$$
\frac{4G.\mathrm{casimir}\,k_1^2}
 {|k|^2(|k|^2+2k_0t+t^2)},\qquad
\frac{16G.\mathrm{casimir}\,k_1^2+8G.\mathrm{casimir}\,t^2}
 {|k|^2(|k|^2+2k_0t+t^2)} .
$$

Their second derivatives at $t=0$ are

$$
 8G.\mathrm{casimir}\left(-\frac{k_1^2}{|k|^6}
      +4\frac{k_1^2k_0^2}{|k|^8}\right),\qquad
 32G.\mathrm{casimir}\left(-\frac{k_1^2}{|k|^6}
      +4\frac{k_1^2k_0^2}{|k|^8}\right)+\frac{16G.\mathrm{casimir}}{|k|^4}.
$$

The submitted projection weights these derivatives by $1/2$ and $-1/4$. Their sum is the original $\mathrm{poleVec}(G,k)$. [Wilson vertices and trace signs][bubbles] · [Separate derivatives](OctoberDeterminantChannels.lean)

On the half-open shell $0<\mu<|k|\le1$, rotation invariance and polarization give angular means $1/4$ for $k_1^2/|k|^2$ and $1/24$ for $k_0^2k_1^2/|k|^4$. The weighted coefficients of $G.\mathrm{casimir}/|k|^4$ are

$$
\tfrac12\,8\left(-\tfrac14+\tfrac4{24}\right)=-\tfrac13,
\qquad
-\tfrac14\left[32\left(-\tfrac14+\tfrac4{24}\right)+16\right]=-\tfrac{10}3.
$$

With the original Fourier weight $(2\pi)^{-4}$, radial integration contributes $2\pi^2\log(1/\mu)$. Thus on every $0<r\le R\le1$,

$$
 \frac{1}{(2\pi)^4}\int_{r<|k|\le R}\!\mathrm{poleVec}(G,k)\,d^4k
 =-\frac{11G.\mathrm{casimir}}{24\pi^2}\log(R/r)
 =-G.\mathrm{slopeConstant}\log(R/r).
$$

[Angular and radial integrals][angular] · [Reconstructed integral](OctoberMomentumShell.lean)

For the finite-torus comparison, fix a strip width $\sigma>0$, ellipticity lower bound $\varepsilon>0$, metric bound $C\ge0$, upper bound $Z\ge0$ on the direct Wilson coefficient, path width $\tau>0$ and path bound $A\ge0$. At any block side $L$, the published regulator is $\mu=1/L$. The torus sides tend to infinity. The path data satisfy the published bounds at width $\tau$ and match the bed kernels, whose metric satisfies the strip bound. The bed satisfies the floor bounds on every side and the signed lattice symmetry on the chosen tori. Under these hypotheses the construction produces a determinant kernel $F$ whose integrated two-leg kernel records the second Taylor coefficient of the finite-torus stationary determinant on plane waves, with an error tending to zero per site. The same $F$ satisfies both the published whole-integral bound and the following shell bound. The constant $B\ge0$ depends only on the six fixed inputs and $G$. [Published hypotheses][horiz] · [Construction of the common kernel](OctoberStationaryConstruction.lean)

For every tested color coordinate $i$, $\mathrm{keelRay}(F,i,k)$ is the transverse momentum derivative selected by the original projection. The lattice error against $\mathrm{poleVec}$ is bounded pointwise by $B|k|^{-3}+B\mu^2|k|^{-6}$ when $\mu\le|k|\le1$. Its radial integrals over $r<|k|\le R$ are

$$
 2\pi^2 B(R-r),\qquad \pi^2B\mu^2(r^{-2}-R^{-2}) .
$$

For $0<\mu\le r<R\le1$, the inequalities $1-r/R\le\log(R/r)$ and $1-(r/R)^2\le2\log(R/r)$ yield

$$
\left|
 \frac{1}{(2\pi)^4\log(R/r)}
  \int_{r<|k|\le R}\!\operatorname{Re}\mathrm{keelRay}(F,i,k)\,d^4k
 +G.\mathrm{slopeConstant}
\right|
 \le\frac{B}{8\pi^2}\left(R+\frac{\mu^2}{r^2}\right).
$$

Hence for any sequence of these data with $R\to0$ and $\mu/r\to0$, the shell coefficient tends to $-11G.\mathrm{casimir}/(24\pi^2)$, including when $R/r\to1$. For the submitted defining $SU(2)$ representation, $G.\mathrm{casimir}=8$, giving $-11/(3\pi^2)$. [Pointwise estimate][waves] · [Uniform shell limit](OctoberShellSlope.lean) · [Color normalization](SU2Dimension.lean)

## Measurement on the finite torus

For a torus with $n$ sites per side, let $t=2\pi/n$. In the submitted finite action $P=\mathrm{PoleTest}(p,R,1/L)$, $p$ is the Wilson clip and $R$ the path data. For the tested color $i$, $\mathrm{transverseMode}(P,i,j)$ is the complexified second Taylor coefficient of $P$ on the two original unit-amplitude plane waves of opposite momenta $\pm jt$ in direction $0$, both polarized in direction $1$. The coefficient includes the Taylor factor $1/2!$ and is divided by the number $n^4$ of sites. For $j=0,1,2$ and $n\ge4$, the centered lift of the positive input momentum is exactly the integer $j$. The momentum-conservation test in the submitted recording therefore returns the corresponding value of $\mathrm{profitable}(F)$. Its error per site is at most $\mathrm{royalty}(z,K)e^{-zn/4}$ for a common strip width $z>0$ and bound $K$ at fixed block data. [Exact torus comparison](OctoberFiniteFourier.lean) · [Submitted finite determinant record][fourier]

The constant and linear Taylor terms cancel in the three-mode difference. The recording error after division by $t^2$ is at most $4\,\mathrm{royalty}(z,K)n^2e^{-zn/4}/(2\pi)^2$, which tends to zero. Along each prescribed sequence of tori,

$$
 \lim_{n\to\infty}\operatorname{Re}
 \frac{\mathrm{transverseMode}(P,i,2)-2\mathrm{transverseMode}(P,i,1)
       +\mathrm{transverseMode}(P,i,0)}{(2\pi/n)^2}
 =\mathrm{alphaPay}(i,\mathrm{profitable}(F)).
$$

The same $F$ satisfies the interior-shell bound above and the submitted estimate
$|\mathrm{alphaPay}(i,\mathrm{profitable}(F))+G.\mathrm{slopeConstant}\log L|\le D$ with $D$ fixed before $L$. [Taylor calculation](OctoberFourierDifference.lean) · [Common finite-torus and shell witness](OctoberStationaryConstruction.lean)

## Bare Wilson energy and the selected top path

Let $U$ be a link configuration on a finite torus. The October chart $\mathrm{input}(y)$ exponentiates the link fluctuation $y$. At unit direct coefficient the startup and the direct-only prescriptions give the Wilson energy on every configuration. Their common matrix $\mathrm{flare}$ is the Hessian at $y=0$ of $y\mapsto\mathrm{energy}(\mathrm{input}(y)U)$ in the published link basis. The vector operator $\mathrm{rankAux}$ adds the published gauge-fixing and regulator matrices to this Hessian. With the ghost operator $\mathrm{grenade}$ at regulator $\mu$, the finite action is exactly

$$
 \tfrac12\log\det\mathrm{rankAux}(U)
      -\log\det\mathrm{grenade}(\mu,U).
$$

[Pointwise identity and startup bounds](OctoberWilsonStartup.lean) · [Original operators][detop]

The same bare Wilson vertices work simultaneously on every finite torus and for every positive regulator. In the full Hessian at the identity, external momenta whose sum is nonzero give zero. For an opposite pair, the Hessian is exactly the sum over all discrete internal momenta of one half the vector loop trace minus the ghost loop trace. Here the Hessian precedes both the Taylor factor and division by the lattice volume. [Finite momentum sum](OctoberFiniteLoopSum.lean)

At finite side $n\ge 4$, let $F$ be the same periodic trace that gives the determinant through `Awards`. Suppose every joint external/internal momentum entry is holomorphic and bounded by $C$ on the published strip of width $\sigma>0$ (`Firm`). With $h=2\pi/n$ the error obeys

$$
\left|\operatorname{Re}\frac{\mathrm{transverseMode}(P,b,2)-2\,\mathrm{transverseMode}(P,b,1)+\mathrm{transverseMode}(P,b,0)}{h^2}
-\mathrm{alphaPay}_b(\mathrm{profitable}(F))\right|
\le\frac{96\pi C}{n\sigma^3}.
$$

The joint real third derivative has norm at most $64C/\sigma^3$. The external second difference contributes at most $32Ch/\sigma^3$ after the Taylor factor $1/2$. The half second derivative has internal Lipschitz constant at most $32C/\sigma^3$ in the four-coordinate sup norm. Averaging the shifted grid with normalized Haar measure gives the original zero mode. Each shift lies within $\pi/n$ of a grid point, giving the remaining $32\pi C/(n\sigma^3)$. Its real zero mode equals the published coefficient by the normalized angular-cube formula. [Finite-mesh theorem](OctoberFiniteMeshSlope.lean) · [Real strip derivatives](OctoberStripDerivatives.lean) · [Haar quadrature](OctoberMomentumQuadrature.lean) · [Coefficient normalization](OctoberTransverseQuadrature.lean)

For a general top path, assume the unmasked action and the bare Wilson energy have equal Taylor derivatives through degree four at the identity in the published chart. Compose both with $(x,y)\mapsto\mathrm{input}(y)\mathrm{input}(x)$. Taking two derivatives in $y$ and setting $y=0$ gives equality through degree two in $x$ of every Hessian entry. The two regularizing matrices and the ghost operator are identical. The finite determinant is a polynomial in its entries. At $\mu>0$ the vector and ghost determinants at the identity are positive, so taking their logarithms preserves the two derivatives. Consequently every finite transverse mode agrees exactly with the bare Wilson measurement, for each torus and each mode number. [Finite Taylor proof](OctoberWilsonGerms.lean) · [Original top-path hypothesis][topjets]

For any fixed clip with direct coefficient at most one, the explicit startup bed has unit metric and ellipticity bounds. Its chosen paths satisfy the published strip bound and lattice symmetries. At $L\to\infty$ the fixed-$L$ volume limits of the three-mode differences, divided by $\log L$, converge to $-G.\mathrm{slopeConstant}$. The same holds on every diagonal whose torus index eventually exceeds the threshold proved for that block. For the defining $SU(2)$ representation the value is $-11/(3\pi^2)$. [Volume limits](OctoberMeasuredSlope.lean) · [Bare Wilson and numerical SU(2) limits](OctoberBareWilsonSlope.lean)

On the selected family $C$ from `Independent.fundedRun` at positive reference penalty, take $L=C.S.\mathrm{block}(s)$ and the finest level $s+1$. On its original torus of side $C.S.\mathrm{side}(s+1,k)$ the selected top path has the same finite transverse modes as the bare energy, at every $s,k$. Let $\mathrm{sample}(s,k)$ denote the three-mode measurement above, and write $\beta(N,k,m)$ for the selected finite inverse coupling at cutoff $N$, period index $k$ and level $m$. The actual block factors tend to infinity. For all sufficiently large period choices $k(s)$ in the diagonal sense above,

$$
\lim_{s\to\infty}
 \frac{\mathrm{sample}(s,k(s))}{\log L}
 =-G.\mathrm{slopeConstant},\qquad
\lim_{s\to\infty}
 \frac{\beta(s+1,k(s),s+1)-\beta(s+1,k(s),s)
            +\mathrm{sample}(s,k(s))}{\log L}=0 .
$$

The first limit measures the regularized determinant. The second uses the inverse couplings from the normalized Wilson history at the very same cutoff and period. [Funded family comparison](OctoberFundedDeterminant.lean) · [Finite running estimate](OctoberCouplingStep.lean)

[detop]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/Spectral/AuxReferences.lean#L43-L46
[topjets]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PCalc/Loop.lean#L93-L103

The fresh Lean kernel replaced the published bubble coefficient, angular integral and stationary construction proofs together. It checked 2,830 project declarations over 3,947 external dependencies with zero duplicate aliases. The stationary replay through the finite-volume, Ward and retuning comparisons checked 64 modules and 117 printed axiom reports. [Replay receipt](stationary_replay.json)

[bubbles]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L82-L141
[angular]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/OneLoop/MomentumIntegral.lean#L176-L306
[horiz]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/Level/Transition.lean#L17-L24
[waves]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L275-L292
[fourier]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/Loops/Fourier.lean#L453-L479

The same regulator gives the determinant slope at every fixed or varying physical period. The third-derivative estimate gives $D L^7/n$ and an absolutely summable tail. Grid parity and the fourth-derivative estimate give a separate bound $D' L^8/n^2$ on the same measured modes. [Derivation](physical_period_determinant.md) · [Second-order estimate](second_order_wilson_sampling.md) · [Scope review](funded_physical_scope_review.md)
