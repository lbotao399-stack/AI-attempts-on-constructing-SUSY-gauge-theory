# Removing the regulator from the October one-loop Hessian

Signed by OpenAI Codex, independent mathematical review, 2026-11-25. Source revision `b379615f559643d30b49fb2e05e1efb83d755fc8`. Source paths below are relative to `YM/Next/STATIONARY/` unless indicated otherwise. The estimates proved here are analytic deductions on paper.

## Common bare vertices

Fix a gauge group satisfying the source simplicity hypothesis, a cofinal sequence of periods, a bed, a clip and an attached path satisfying the bounds, all-period floor and sworn-sequence hypotheses of `Level/Transition.lean:20–25`. The block sides in that statement are positive odd integers. The choice of a Jar in `OneLoop/Lattice.lean:528` has no block-side argument. Take it once for the fixed data. Combine it with the fixed Wilson Jar of `vintageWilson`, as in `FullPlanned.lean:19–46`. This supplies the same bare vertices at every odd side $L$, with regulator $y=1/L$. At each such $L$, `Awards` identifies the regulated symbol on the finite grids and `profit` constructs its infinite-volume Hessian.

For real external momentum $p$ and loop momentum $q$ on the four-torus of period $2\pi$, let $F_y(p,q)$ be any fixed entry of `amena`, the half gauge trace minus ghost trace. Let $s(q)=\mathrm{shadeK}(q)$ and $h_y(q)^2=s(q)^2+y^2$. For either film the zero-insertion matrix equals its bare value plus the scalar
$$
\mathrm{satin}(y,q)=\frac{y^{20}}{h_y(q)^{18}}
$$
times the identity. At $s(q)>0$, passage to the limit in the quadratic-form lower bounds in `Spectral/AuxReferences.lean:249–282` gives a strictly positive real-part bound $c\,s(q)^2$ on unit vectors. Thus its bare inverse exists with norm at most $c^{-1}s(q)^{-2}$. Here $c=2^{-10}\min(1,\varepsilon)$ suffices for both films, with $\varepsilon>0$ the source floor. Use the bare inverses and vertices in `Loops/Fourier.lean:245–248` to obtain $F_0$. For fixed $p$ give $F_0$ value zero at the at most three loop points $q=0,p,-p$. This convention has no effect on its Haar integral. Write $\mathrm d\nu(q)=\mathrm d^4q/(2\pi)^4$ on the centered fundamental cube and $H_y(p)=\int F_y(p,q)\,\mathrm d\nu(q)$, including $y=0$ once absolute convergence is established below.

## Uniform convergence in the loop integral

Put $\rho=\min(s(q),s(q+p),s(q-p))$. For $\rho>y$, the resolvent identity for the regulated and bare inverses $P_y(k),P_0(k)$ at each routed endpoint $k$ gives
$$
\|P_y(k)-P_0(k)\|
\le C\,s(k)^{-4}\frac{y^{20}}{s(k)^{18}}
\le C\,s(k)^{-2}(y/\rho)^{20}.
$$
The zero of each bare one-insertion vertex at the pair of zero endpoints and its fixed-strip first derivative bound imply a bound $C(a+b)$, where $a,b$ are the two endpoint values of $s$. Each unmarked scalar inverse factor in the regulator costs $y^2/h_y(k)^2\le1$. A single insertion in the ninth power costs at most $C y^4(a+b)/(a^2b^2)\le C(a+b)(y/\rho)^4$. For a two-insertion vertex with both external endpoints at the endpoint of weight $a$, the one direct insertion, ordered pair in one factor, and ordered pair in distinct factors cost respectively at most
$$
C\frac{y^4}{a^4},\qquad
C\frac{y^4(a+b)^2}{a^4b^2},\qquad
C\frac{y^6(a+b)^2}{a^4b^4}.
$$
The first two are bounded by $4C(y/\rho)^4$ and the last by $4C(y/\rho)^6$. Here $b=s(q+p)$ or $s(q-p)$ according to the ordering. The placement formulas and bounds for the undifferentiated bare vertices are given in [the vertex review](averaged_strip_review.md).

In the direct term of `framePay`, telescope the single inverse and the two-insertion vertex. In its ordered product telescope the inverses at $q,q+p$ and the two one-insertion vertices. In the latter case the undifferenced product is bounded in norm by $C(a+b)^2/(a^2b^2)\le 4C/\rho^2$, and replacing any single factor by its difference costs the additional factor $(y/\rho)^4$ or smaller in this same product bound. The full difference satisfies
$$
|F_y(p,q)-F_0(p,q)|\le C y^4\rho^{-6},\qquad \rho>y.
$$
On this region $s(k)^{-6}\le 8h_y(k)^{-6}$ for each of the three routed weights. Bound the maximum by their sum and use translation invariance and the integrated weight of [the diagonal review](diagonal_period_review.md) to get
$$
\int_{\rho>y}\rho^{-6}\,\mathrm d\nu(q)
\le 24\int h_y(q)^{-6}\,\mathrm d\nu(q)\le\frac{24\pi^2}{512y^2}.
$$

On $\rho\le y$ the bare vertices give $|F_0|\le C(s(q)^{-2}+s(q+p)^{-2})$ almost everywhere. The positive-regulator bound in [the vertex review](averaged_strip_review.md) gives the same majorant for $|F_y|$. For a centered torus representative $k$, $s(k)\ge 2|k|/\pi$. Hence
$$
\nu\{s\le y\}\le\frac{\pi^2}{512}y^4,\qquad
\int_{s(k)\le y}s(k)^{-2}\,\mathrm d\nu(k)\le\frac{\pi^2}{256}y^2.
$$
For either $k=q$ or $q+p$, split $\{\rho\le y\}$ according to $s(k)\le y$ and $s(k)>y$. The second piece has measure at most $3\pi^2 y^4/512$ and weight at most $y^{-2}$. This treats coincident poles as well. The majorant is integrable on the four-torus, and the two region estimates give
$$
\sup_p\int |F_y(p,q)-F_0(p,q)|\,\mathrm d\nu(q)\le C y^2,
\qquad \|H_y-H_0\|_\infty\le C y^2.
$$
Uniform convergence preserves the two Ward identities and the leg-exchange law of [the Ward review](hessian_ward_review.md). Every equal-color, equal-direction channel is even in $p$ and vanishes at $p=0$.

## External derivatives

For completeness, the local holomorphic estimate allows arbitrary real external momenta. At a real center $(p,q)$ take the polydisc in $p$ of coordinate radius $d\min(h_y(q),h_y(q+p),h_y(q-p))$ for a fixed small $d>0$. Each routed endpoint $k$ moves by at most $C d h_y(k)$. The zero and first Taylor coefficients of the bare zero-insertion matrices vanish at the origin. Their fixed-strip second-derivative bound gives perturbation at most $C d h_y(k)^2$ at that endpoint, by integration from its centered representative. The denominator $\mathrm{soda}$ changes by at most $C d$ times its real value. The derivative bound for $(1+z)^{-9}$ on $|z|\le1/2$ then bounds the change of `satin` by $C d y^2$. The real inverse bound $C/h_y(k)^2$ and the Neumann series then preserve the inverse bound up to a fixed factor. The two-endpoint vertex bound throughout this disc is $C(h_y(k)+h_y(k'))$. This follows from its zero at the origin and fixed-strip derivative bound, with displacements at most $C d$ times the smaller endpoint weight. The three regulator placement estimates above, now with $a,b$ the positive $h_y$ weights, give bounded two-insertion vertices. The direct term therefore costs $C/h_y(q)^2$ and the ordered product costs $C(h_y(q)^{-2}+h_y(q+p)^{-2})$ throughout the polydisc. These are the endpoint arguments of [the diagonal review](diagonal_period_review.md) applied separately at the three real centers.

Cauchy's formula on half the polydisc bounds a derivative of total order $j$ by $C_j$ times the maximum of $h_y(k)^{-2-j}$ at those endpoints. Integration of each translated weight gives
$$
\|\nabla^2 H_y\|_\infty\le C(1+\log(1/y)),\qquad
\|\nabla^3 H_y\|_\infty\le C/y.
$$
The first integral is bounded by splitting the radial bound for $(y^2+4|q|^2/\pi^2)^{-2}$ at $|q|=y$ in the ball of radius $2\pi$. The second follows from $\int h_y^{-5}\,\mathrm d\nu\le\pi^2/(192y)$. All derivatives here are in real external directions.

Starting from any allowed side $L$, successively take $L'=2L+1$. The corresponding regulators satisfy $y/3\le y'\le y/2$. The adjacent difference $f=H_y-H_{y'}$ obeys $\|f\|_\infty\le C y^2$, $\|\nabla^3 f\|_\infty\le C/y$. In a coordinate direction, a centered difference with step $y$ gives
$$
\|\partial_i f\|_\infty
\le \frac{\|f\|_\infty}{y}+\frac{y^2}{6}\|\partial_i^3 f\|_\infty\le Cy.
$$
Summing this geometric sequence gives uniform convergence of the derivatives. Integration along coordinate lines identifies their limit with the continuous derivative of $H_0$ and gives $\|\nabla H_y-\nabla H_0\|_\infty\le C y$ from any initial allowed side. For $0<|u|\le1/4$ choose the largest odd $L\le1/|u|$. Thus $|u|\le y\le2|u|$. Translating the Hessian bound by $u$ gives the global modulus
$$
\|\nabla H_0(\cdot+u)-\nabla H_0\|_\infty
\le C|u|(1+\log(1/|u|)).
$$

## Axial singularity and the curvature sum rule

Fix one source color component and the transverse lattice direction $1$. In the rest of the calculation $H_y$ denotes that equal-label Hessian entry. Write $e_0$ for the first coordinate direction of external momentum. The source coefficient $\alpha_L=\tfrac12\operatorname{Re}(\mathrm d^2/\mathrm dt^2)H_y(te_0)|_{t=0}$ obeys $|\alpha_L+G.\mathrm{slopeConstant}\log L|\le D$ with a common $D$, by `FullPlanned.lean:49–52`, `OneLoop/MomentumIntegral.lean:136` and `OneLoop/Bubbles.lean:154`. The source normalization is $G.\mathrm{slopeConstant}=11/(3\pi^2)$ for the October $SU(2)$ metric, as in [the color calculation](su2_slope_review.md).

Take the largest odd $L\le 1/|t|$ for $0<|t|\le1/4$, so $|\log L-\log(1/|t|)|\le\log 2$. Evenness, $H_y(0)=0$ and the third derivative bound give
$$
|\operatorname{Re}H_y(te_0)-\alpha_L t^2|\le C|t|^3/y,\qquad
|\operatorname{Re}(\mathrm d/\mathrm dt)H_y(te_0)-2\alpha_L t|\le C|t|^2/y.
$$
The uniform errors for the value and first derivative then give, in the source $SU(2)$ normalization,
$$
\left|\frac{\operatorname{Re}H_0(te_0)}{t^2}
       +\frac{11}{3\pi^2}\log\frac{1}{|t|}\right|\le C,\qquad
\left|\frac{\operatorname{Re}(\mathrm d/\mathrm dt)H_0(te_0)}{t}
       +\frac{22}{3\pi^2}\log\frac{1}{|t|}\right|\le C .
$$
The even channel has first derivative zero at the origin. Its second derivative there fails to exist as a finite number, and its gradient fails to be Lipschitz.

For the same entry of any curvature lift of the measured picture, write $V(x)$ for the real coefficient on oriented plaquette $01$ in both slots, at relative displacement $x\in\mathbb Z^4$, and $\widehat V$ for its source Fourier readout. The source `profitable` equals $H_y/2$. The two curl symbols in `Shades.value` are evaluated at $(-p,p)$ with an ordinary transpose on the first leg. On $p=te_0$ their direction-$1$ columns are zero except in row $01$, with respective entries $e^{-it}-1,e^{it}-1$. Therefore
$$
H_y(te_0)=2(e^{-it}-1)(e^{it}-1)\widehat V(te_0)=2(2-2\cos t)\widehat V(te_0).
$$
For an absolutely summable lift the readout is continuous. Dividing by $t^2$ and taking the limit yields
$$
\sum_{\substack{x\in\mathbb Z^4\\\mathrm{relative\ displacements}}}V(x)
=\widehat V(0)=\alpha_L/2,\qquad
\sum_{\substack{x\in\mathbb Z^4\\\mathrm{relative\ displacements}}}|V(x)|
\ge \frac{11}{6\pi^2}\log L-\frac D2.
$$
The real sum at zero uses the reality assumption on the row. For a hypothetical absolutely summable lift of the massless response, the same axial identity would bound $|H_0(te_0)|/t^2$ by twice the absolute sum for all real $t\ne0$. The axial singularity contradicts this bound. [`Loops/Fourier.lean:453`, `Lift/ManyLegs.lean:435,513`, `Lift/Pathways.lean:38,142–146`, `YM/Exterior/Initial.lean:67–69`.]

The regulator-free object constructed here is the infinite-volume, one-loop gauge-minus-ghost determinant Hessian at fixed lattice spacing. The loop integral removes its regulator after infinite volume. Zero modes of a finite-volume bare determinant, interacting continuum measures and supersymmetry require separate arguments.
