# A negative local reflected form at fixed physical separation

Take the zero-flux periodic massless four-corner law on the physical torus of side $\ell$, with lattice spacing $a=\ell/N$, $6\mid N$. There exists a bounded continuous gauge-invariant observable, built from fixed smooth physical test functions and a fixed contractible spatial box, whose reflected expectation has strictly negative limit as first $g\downarrow0$ and then $N\to\infty$. The same test works for site and link reflection. The test support has positive physical distance from both time reflection planes.

## 1. The four compact plaquette averages

Choose a real nonnegative smooth function $b$ of integral one supported in $(\ell/8,\ell/4)$. First take the constant spatial weight $w=\ell^{-3}$. For any real smooth spatial $w$ of integral one and site $x$ use the weights $\int_{C_x} b(t)w(\mathbf y)\,dt\,d^3\mathbf y$, where $C_x$ is the centered physical four-cell. Form weighted sums of the skew plaquettes

$$
P_{+2,+3},\qquad P_{+3,+1},\qquad P_{+1,+2},\qquad
\tfrac12(P_{+0,+1}-P_{-0,+1}).
$$

Transport each to a common positive-time root by conjugation along lattice paths in that half, and multiply every sum by $N^2/g$. Denote the first three Pauli vectors by $B_{23},B_{31},B_{12}$, set $B_{13}=-B_{31}$, and denote the fourth by $E$. This normalization multiplies the physical curvature average by $\ell^2$. All four vectors transform by a single rotation at their common root. Time reflection preserves the magnetic orientations and interchanges the two temporal plaquettes, so $E$ has odd reflection parity. In the reflected test the weights, paths and root are reflected as well.

For fixed $N$ use the compact weak-coupling limit in the rooted central charts. Writing the link logs as $\sqrt g\,X+gY$, each skew plaquette divided by $g$ tends on bounded rescaled sets to its oriented curl of $Y$ plus $[X_u,X_v]$ for its signed directions $u,v$. Transport conjugations tend to the identity. The normalized law gives a centered transverse Gaussian $Y$ independent of the constant matrix $Z=NX$. The density of $Z$, with four Pauli rows $Z_\mu$ in an orthonormal frame, is the normalized multiple of

$$
\det(Z^TZ)\,
\exp\!\left[-\tfrac12\sum_{\substack{\mu<\nu\\\mathrm{coordinate\ planes}}}
 |[Z_\mu,Z_\nu]|^2\right]\,d^{12}Z .
$$

It has no dependence on $N$. This follows from the quartic and full massless Majorana Pfaffian in the fixed-period compact theorem. All sixteen central seams give the same vector contractions. Bounded continuous invariant functions of both root families converge by tightness of these charts. [Compact chart and tails](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d8649ee/n1/weak_coupling_measure.md) · [Four-corner extension, §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d8649ee/n1/twisted_small_volume.md)

## 2. The negative Gaussian cross covariance before the electric reflection sign

At $w=\ell^{-3}$ every spatial curl sums to zero. The limiting magnetic vectors are $B_{ij}=[Z_i,Z_j]$, even after time reflection. In the electric curl the spatial difference of the temporal link sums to zero. The remaining part is the centered time difference of the unit spatial mode $Y_1^0(t)=N^{-3/2}\sum_{\mathbf x,\,\mathrm{spatial\ sites}}Y_1(\mathbf x,t)$. With $b_t$ the integral of $b$ on time cell $t$, the electric vector in this limit is

$$
E=[Z_0,Z_1]+
\sqrt N\sum_{\substack{t\\\mathrm{time\ cells}}}
b_t\,\frac{Y_1^0(t+1)-Y_1^0(t-1)}{2}.
$$

The multiplier of the centered difference on mode $k=2\pi j/N$ is $\mathrm i\sin k$. For the Gaussian term at the reflected support, evaluate the same positive coordinate orientation there, so the observable's electric reflection contributes an additional minus sign. Before that minus sign, the cross covariance per Pauli color is

$$
\sum_{\substack{s,t\\\mathrm{time\ cells}}}
b_s b_t
\sum_{\substack{k\ne0\\\mathrm{temporal\ momenta}}}
 e^{\mathrm ik(s+t-d)}\frac{\sin^2 k}{H_1(k)},\qquad
d=0\text{ for site reflection},\quad d=1\text{ for link reflection}.
$$

Here $H_1(k)$ is the native transverse temporal-axis Hessian. The unit-row covariance has a factor $1/N$, canceled by the two factors $\sqrt N$. With $x=2-2\cos k$ and $H_1=xh(k)$, the multiplier equals $\cos^2(k/2)/h(k)$, an analytic periodic function on a strip of positive width and of value one at zero. Indeed $h$ is analytic there before inversion, is positive on the real circle and has $h(0)=1$ by the native image formula. Let $C e^{-\kappa|n|}$ bound the Fourier coefficients in a narrower strip. The full temporal sum at an integer separation $n$ is $N$ times the sum of those coefficients at $n+jN$, $j\in\mathbb Z$. On the stated supports $\min_{j\in\mathbb Z}|s+t-d+jN|\ge N/5$ for all sufficiently large $N$. Thus the full sum tends uniformly to zero there. Omitting the value one at $k=0$ yields cross covariance tending to $-1$. The two limits of $d$ agree.

The one-half Gaussian variance per color tends to $\ell\int b(t)^2\,dt-1$. In fact the weighted full sum is the sum of $|\sum_t b_t e^{ikt}|^2\cos^2(k/2)/h(k)$ over temporal modes. At fixed integer frequency the multiplier tends to one, and the cell-weight Fourier amplitudes have uniform rapid decay in the centered integer frequency by discrete summation by parts. Parseval for the time circle gives the asserted limit after omitting the zero mode. The joint electric Gaussian pair therefore converges, independently of $Z$.

## 3. Conditioning on the spatial magnetic fields

Let $S$ be the three-by-three real matrix with spatial rows $Z_1,Z_2,Z_3$. On its invertible locus, condition on $S$. For the temporal color vector $z=Z_0$ the conditional density, up to its normalization, is

$$
\exp\!\left[-\tfrac12 z^T
 (\operatorname{tr}(S^TS)\mathbf1-S^TS)z\right]
\big[1+z^T(S^TS)^{-1}z\big]\,d^3z .
$$

The first factor follows by summing $|z\times Z_i|^2$. The second follows from $\det(S^TS+zz^T)=\det(S^TS)[1+z^T(S^TS)^{-1}z]$. For the spatial rows $Z_1=e_1$, $Z_2=e_2$, $Z_3=e_3/10$ in the Pauli frame, the Gaussian precision is $\operatorname{diag}(101/100,101/100,2)$ and the polynomial multiplier is $1+z_1^2+z_2^2+100z_3^2$. Gaussian fourth moments yield

$$
\mathbb E[z_3^2\mid S]
=\frac12+\frac{2\cdot100(1/2)^2}{\,1+200/101+50\,}
=\frac{15451}{10702}>1.
$$

At these rows $B_{13}=-e_2/10$ and $(B_{13},[z,Z_1])=-z_3/10$. Let $G_B$ be the three-by-three real Gram matrix of $(B_{23},B_{31},B_{12})$. Their rows form the cofactor matrix of $S$, so

$$
G_B=\det(SS^T)(SS^T)^{-1},\qquad
SS^T=\sqrt{\det G_B}\,G_B^{-1}.
$$

The conditional value

$$
\mathbb E[(B_{13},[Z_0,Z_1])^2\mid S]-|B_{13}|^2
$$

depends only on $G_B$. Indeed $SS^T$ determines $S$ up to a common orthogonal color transformation. Both commutators transform as pseudovectors under this transformation, and the conditional density transforms by the corresponding change of variable in $z$. The conditional value is continuous for invertible $S$ by the Gaussian formula, and equals $4749/1070200$ at the displayed rows. Choose a nonnegative smooth cutoff $\eta$ equal to one near $\operatorname{diag}(1/100,1/100,1)$, compactly supported inside a neighborhood of positive definite Gram matrices where this conditional value exceeds $4749/2140400$. That neighborhood has positive probability from the strictly positive reduced density at invertible spatial matrices.

First consider $\eta(G_B)(B_{13},E)$ in the limiting joint law. The odd sign of the reflected $E$, independence of the centered electric Gaussian, and its raw cross covariance $-1$ give the reflected form

$$
\mathbb E\left[\eta(G_B)^2
 \left(|B_{13}|^2-
       \mathbb E[(B_{13},[Z_0,Z_1])^2\mid S]\right)\right]
\ \le -\frac{4749}{2140400}\mathbb E[\eta(G_B)^2]<0 .
$$

On the cutoff support the singular values of $S$ are bounded above and below by positive constants. The conditional Gaussian times quadratic density then has a uniformly bounded second moment. The electric Gaussian has finite variance. With $T_R(y)=\max(-R,\min(y,R))$, dominated convergence for the product at the two times permits a single finite $R$ with the same strict sign for

$$
F=\eta(G_B)\,T_R((B_{13},E)).
$$

Use this same bounded continuous function of the four compact vectors at every cutoff. The finite-$N$ gauge invariance follows from invariance of the Gram matrix and the Pauli pairing. Oddness of $T_R$ preserves the electric reflection sign. Its boundedness permits both sequential limits of expectations directly from the joint law. No continuum gluino sources or replacement of the periodic spin structure enter this calculation.

## 4. Restriction to one contractible spatial box

Choose smooth nonnegative unit-integral $w$ supported inside a coordinate box of side strictly smaller than $\ell$. Such weights approach $\ell^{-3}$ in $L^2$ by removing successively narrower strips at one spatial cut of each circle and normalizing. Keep the same $b,\eta,R$. For each of these fixed $w$ the constant matrix commutators in §1 retain coefficient one. The Gaussian curvature contribution to the change from uniform weight has variance bounded by

$$
C\ell^4\|b\|_2^2\|w-\ell^{-3}\|_2^2 .
$$

Indeed the Fourier multiplier of the lattice curl covariance has bounded operator norm by transverse coercivity. The temporal electric clover is a signed-plaquette average, so its linear curl differs from a forward temporal plaquette curl by a temporal average with norm at most one. The factor in §1 is $\ell^2/a^2$, and the cell averages satisfy $a^{-4}\sum_{x,\,\mathrm{cells}}|\int_{C_x}f|^2\le\|f\|_2^2$. These prove the bound at every fixed lattice after the $g$ limit, by lattice Parseval, also for each reflected field. For smooth fixed $w$, covariance convergence as $N\to\infty$ follows by fixed-mode convergence of the curvature multiplier and uniform decay of the cell transforms by summation by parts. This argument retains the $\mathbf p=0$ sector, with the common four-dimensional zero Fourier mode omitted from $Y$. [Curvature multiplier and cell transforms](local_photon_continuum.md)

Couple the smoothed and uniformly weighted limiting fields with the same $Z$ and Gaussian curvature. The variance estimate gives convergence in probability of all eight vectors as $w\to\ell^{-3}$ in $L^2$. The clamped reflected products are bounded continuous functions of these vectors. Their expectations therefore converge to the strictly negative result of §3. Fix one compactly supported $w$ giving negative reflection for both planes. For sufficiently large $N$ its plaquettes and transports fit inside a fixed larger contractible box and strictly inside the positive time half. The transport paths can be chosen in that box; at fixed $N$ their adjoint actions tend to the identity in every central chart.

The continuum expectation here is a finite periodic-spin torus expectation in the indicated ordered limit. Existence or reflection positivity of a vacuum continuum theory on the physical running-coupling trajectory would require additional limits.
