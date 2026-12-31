# Selecting a vacuum without a pointwise bound on its energy

The proof uses the physical estimates listed in [Seven](SlopeSelection/Seven.lean). The key issue is a possible concentration of the logarithmic derivative of a partition ratio near complex zeros. An estimate on its negative part after clipping need not bound the integral of the full positive part. Instead we compare both clipped parts on real intervals with carefully chosen endpoints.

## 1. Two holomorphic functions on each original box

Write $I=[l,r]$, $c_1=C_1$, $k=\ell K$, $V_i=3^{4i}$. For period index $i$ and cutoff $N$ write $D=e^{-w} Z_A$, $P=e^{-w} Z_P$ on $I$. Their holomorphic extensions come from the **same** scalar $W$ and bare coupling $b$. The formulas use the actual [finite partition functions](../lattice_gap_dag_20261229/LatticeDag/Split/Partition.lean). We have $D>0$ and $P\ge0$ there. At a fixed box put

$$
 \tau=(1+K i+k N)^{-1},\quad B=P+\tau D,\quad A=B+D,\quad
 u=V_i^{-1}\log(A/B),\quad g=u'.
$$

Both blends are positive on $I$, including where $P=0$. The smoothing only enters this auxiliary function. In particular the energy and the sign input still use the original ratio. The complex upper bounds on both blends are exponential in $V_i$, with a common constant.

Here are details of the lower estimate used to control their zeros. The first $k$ boxes have a lower bound for $P$ by `SmallBoxes`. Inductively keep a point $y$ of the interval $J=[l+c_1,r-c_1]$ with $P(y)\ge e^{-A_0 V_i}$. To pass from $(i,N+K)$ to $(i+k,N)$ use `reach` from the original one-point proof. It gives $x$ between $y$ and $y+c_1$ with the very same bare coupling. The magnetic lattice is identical, including its size. `ScalarShift` bounds the change of scalar in the needed direction, so the new value at $x$ is at least

$$
   \exp(-\eta V_{i+k}-A_0 V_i).
$$

The three-lines estimate in [Magnetic](SlopeSelection/Magnetic.lean) moves the good point back to $J$. If every value there were below $e^{-A_0 V_{i+k}}$, the upper bound on the disk and the three-lines estimate at $x$ would contradict this displayed lower bound. One can take $A_0$ at least $4(M+\eta)+1$ and large enough for the first boxes, for nonnegative upper constants $M,\eta$. This argument uses $r-l\ge4c_1$ and $V_{i+k}\ge81V_i$. The blends dominate $P$ on the real interval. Separately, `Recon.OnePt.onePoint` controls $D$ for the vacuum deficit.

## 2. Clipping and the complex rectangle

Let $T(s)=\min(1,\max(s,0))$. There is a nonnegative continuous $G$ on $I$ for each box. Its integral is uniformly bounded, also after the one-step changes of variable used below. It bounds $u$ from above. If $a\le b$ in $I$ and $G(a),G(b)\le W_0$, then for $0<p\le1/2$

$$
 \int_a^b T(g)\le u(b)-u(a)+
 20p\left(K_0^2(r-l)+2W_0^2\int_0^h y^{-1/2}\,dy\right)
 + C_p\int_I T(-g). \tag{1}
$$

Here $h>0,K_0$ are uniform and $C_p$ is finite for each fixed $p$. The comparison precedes all limits. We explain the analytic ingredients of [interval_bound](SlopeSelection/Inequality.lean).

**Factorization.** Rescale a disk about the good point and divide by a common exponential upper bound. Use the upstream Schur factorization on the unit disk. For each function the number of zeros through radius $2/3$, counted with multiplicity, is $O(V_i)$. The residual factor $f$ is zero-free on this smaller disk and $-\log|f(0)|\le B_0 V_i$. In [Residual](SlopeSelection/Residual.lean) take a primitive $F$ of $f'/f$ vanishing at the centre. For $E=\exp(F/V_i)$ we have $|E|=(|f|/|f(0)|)^{1/V_i}$. Thus $|E|\le e^{B_0}$ and Harnack gives $|E|\ge e^{-3B_0}$ through radius $1/3$. Cauchy's bound on circles of radius $1/4$ now controls $(f'/f)/V_i=E'/E$. The denominators of the Blaschke factors also give a uniformly bounded contribution after division by volume.

**Reflection.** In the simple-pole part of each logarithmic derivative replace $z_j$ by $\alpha_j$ equal to $z_j$ in the lower half-plane and $\overline{z_j}$ otherwise. For real $x$ this preserves the real part of $(x-z_j)^{-1}$. On the closed rectangle over $I$ of height $h=\min(1,R/32)$ the reflected poles are absent because neither blend vanishes on $I$. The real part of $i/(z-\alpha_j)$ is nonnegative. Multiply each lifted derivative by $i$ and add the same sufficiently large real constant to both. The resulting holomorphic functions $U,V$ have real parts at least one, with

$$
 F_0=-i(U-V),\quad \Re F_0(x)=g(x),\quad
 |U(x+iy)|+|V(x+iy)|\le G(x)y^{-1/4}\quad(0<y\le h).
$$

On the top side the sum is bounded by $K_0$. The function $G$ is a constant plus a fixed multiple of $V_i^{-1}\sum_j |x-z_j|^{-3/4}$ in physical coordinates, summing over both lists. The inequality on the vertical sides follows by using the bounds $|x-z_j|^{-1}$ and $1/y$ on each reflected pole with exponents $3/4$ and $1/4$. The same weights dominate the negative logarithms in the factorization, giving $u\le G$. To integrate each weight after an increasing map $\xi$ with $\xi(y)-\xi(x)\ge\kappa(y-x)$ for $y\ge x$, split at the nearest point of the image to $\Re z_j$. The two integrals are bounded by multiples of $\int_0^{r-l}(\kappa t)^{-3/4}dt$. See [Weight](SlopeSelection/Weight.lean) and [Endpoint](SlopeSelection/Endpoint.lean).

**Damping.** Use the principal powers on the right half-plane. Put

$$
 W_p=U^{-p}V^{-p},\qquad
 H_p=1-W_p+F_0W_p+4p(U+V)+p(U^{1-p/2}+V^{1-p/2}).
$$

Then $|W_p|\le1$, $\Re W_p\ge0$, $|\Im W_p|\le4p$. Since $|\Im F_0|\le \Re U+\Re V$, the linear term covers the imaginary cross term. When $g\ge0$, $1-\Re W_p+g\Re W_p\ge T(g)$. When $-1\le g<0$ the loss is at most $|g|$. When $g<-1$, set $m=\max(|U|,|V|)$. The possible loss $2m^{1-p}$ is bounded by a constant $C_p$ plus $p\cos((1-p/2)\pi/2)m^{1-p/2}$, available from the last term. Consequently $T(g)\le\Re H_p+C_p T(-g)$.

[Barrier](SlopeSelection/Barrier.lean) gives $|H_p-F_0|\le20p(|U|+|V|)^2$. Apply the rectangle integral identity to this difference. The top and the two vertical sides give exactly the $p$ term of (1). On the bottom, $\int_a^b\Re F_0=u(b)-u(a)$.

## 3. The sign controls the negative clipped integral

Start with an arbitrary increasing sequence of cutoffs. Extract a single subsequence on which $D,P,b'$ converge locally uniformly for every period and every fixed translated cutoff $N+jK$. Only the unshifted readings enter the selected trajectory. The real lower bounds at moving points ensure that the limiting $D$ and $P$ at each period are nonzero functions. Discard their finite sets of zeros on $I$ and the two endpoints, then intersect over all periods. These are null sets for each chosen extraction.

Write $\rho=P/D$ on the real interval. At points where $P>0$, [conversion](SlopeSelection/Scale.lean) is the exact identity

$$
 g=\frac{4\pi^2}{3}\,\Re b'\,
     \frac{\rho}{(\rho+\tau+1)(\rho+\tau)}\,e_{i,N}.
$$

The local inversion of the bare coupling uses its positive real slope. The quotient derivative uses the original smooth functions. At almost every $x$ of the extracted limit the ratio tends to a positive number $\rho_i(x)$, at most one by the twist estimate **after** the cutoff limit. There $P>0$ eventually. The energy converges by the quotient rule and the convergence of derivatives. In [Speed](SlopeSelection/Speed.lean) the multiplier tends to

$$
 \lambda_i(x)=\frac{4\pi^2}{3}\frac{\Re \lim b'_{i,N}(x)}{1+\rho_i(x)}.
$$

It lies between two strictly positive constants $a_*,b_*$ independent of $i,x$ and the extraction. At the same points the vacuum deficit is $H_i=-\log|D_i|/V_i$.

[Limits](SlopeSelection/Limits.lean) supplies $\theta>0$ and $C<\infty$ **before** the cutoff extraction such that $\int_I e^{\theta H_i}\le C$ for every extracted limit and period. Fix $\delta>0$. Apply the original sign on $H_i\le-\log(\delta)/\theta$ with error $\delta/b_*$. For all sufficiently large $i$, uniformly in the extraction,

$$
 T(-\lambda_i e_i)\le \delta+\delta e^{\theta H_i}.
$$

Above the threshold the second term alone is at least one. Thus the integral can be made arbitrarily small. By bounded convergence the integral of $T(-g)$ converges along each extraction. A sequence violating the required bound at any sufficiently large fixed period would admit just such an extraction. This gives the order of quantifiers [negative_vanishes](SlopeSelection/Transfer.lean)

$$
 \forall\varepsilon>0,\quad
 \forall^\infty i,\quad \forall^\infty N,\quad \int_I T(-g_{i,N})\le\varepsilon .
$$

The cutoff threshold can depend on $i$. No sign is asserted at finite cutoff.

## 4. The same right endpoint for finitely many periods

On the right strip $[r-c_1,r]$, the coupling shift supplies $y=\xi(x)\in[x-c_1,x]$. The real two-sided rate bounds on the original family give a uniform lower separation $\kappa>0$ and continuity for $\xi$. The lattice size, bare coupling and $\tau$ match exactly between $(i+k,N,x)$ and $(i,N+K,y)$. Hence the shared scalar cancels, and

$$
 V_{i+k}u_{i+k,N}(x)=V_i u_{i,N+K}(\xi(x)),
 \qquad 2u_{i+k,N}(x)\le u_{i,N+K}(\xi(x)).
$$

For a chain of $m$ such steps take the sum of the current endpoint bound $G(x)$ and both $G(x)$ and $G(\xi(x))$ for each earlier box, with the corresponding one-step map. Each summand costs at most a uniform $M_0$ in integral over the strip. One common $x$ makes their sum at most $W_m=(2m+1)M_0/c_1$. Only one-step images of this same $x$ are needed.

Choose $m$ first. For this fixed $W_m$, choose $p$ small enough that the first error in (1) is at most $\varepsilon/2$. With $C_p$ fixed, take the period and then the cutoff large enough that the second error is at most $\varepsilon/2$ in all $m+1$ boxes. [History](SlopeSelection/History.lean) and [Tail](SlopeSelection/Tail.lean) implement this finite induction. Apply (1) to the earlier box from $\xi(x)$ to $x$. Nonnegativity of the clipped integral gives $u_{\rm earlier}(\xi(x))\le u_{\rm earlier}(x)+\varepsilon$. Induction from the oldest bound $W_m$ gives

$$
 u_{\rm current}(x)\le 2^{-m}W_m+\varepsilon.
$$

Select a left endpoint in $[l,l+c_1]$ with bound at most $W_m$. Its potential is nonnegative. One final application of (1) gives $\int_J T(g)\le2^{-m}W_m+2\varepsilon$. The first term can be made arbitrarily small when choosing $m$. The auxiliary endpoints are discarded.

## 5. Return to a single physical trajectory

Take one joint cutoff extraction. By bounded convergence and the two estimates, the integral over $J$ of $T(\lambda_i e_i)+T(-\lambda_i e_i)$ tends to zero. Convergence in measure gives one subsequence of periods $q$ with almost everywhere convergence. [Remove](SlopeSelection/Remove.lean) uses $\lambda_i\ge a_*$ to deduce $e_{q(n)}(x)\to0$ on that same set. Fatou applied to the exponential deficits along $q$ gives a further bounded-deficit subsequence at almost every point.

The original countable conditions hold on a full-measure subset of $[l+c_1,r]$, hence also of $J$. Its length is positive. Choose one point in the intersection, then use its further subsequence. At each selected period the vacuum limit is at least $e^{-V_i B_*}$ for the common deficit bound $B_*$. Relaxing to $B_*+1$ gives the eventual inequality required for `VacuumLower`, without a uniform cutoff threshold over all periods. The very same trajectory has `Choice`. The two original post-selection constructions now apply unchanged.
