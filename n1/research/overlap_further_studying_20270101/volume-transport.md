# From compact windows to the full AP torus by reflection in four axes

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the hypotheses of
[Separated regularity](separated-regularity.md),
[One neutral pair](one-pair-volume.md) and its cited notes.
In particular the finite-period continuum functional has reflection
positivity on **each** axis, the field and energy hypotheses hold
on the massless selection, and the vacuum compressions of the two
mass marks agree. We prove the transport of the separated moments
within these hypotheses. We need no finite-volume mass gap, no
current bound at a growing separation, and no estimate of the
difference between the free energies for two spin structures.

## 1. Result

In the notation of One neutral pair and [Volume law](volume-law.md),
\[
              G_L\longrightarrow\xi,\qquad
              J_k\longrightarrow\xi^k\quad(k\ge1\text{ fixed}).       \tag{1}
\]
The cutoff limit always precedes the period limit. For any fixed
$\delta>0$ the convergence of the smooth chiral moments is uniform
when all time distances in one axis exceed $\delta L$.
When $\xi>0$, the actual normalized leading sector coefficients
therefore obey Volume law (4), with just the same-sign contact
$c$ left to determine. In particular the collision-subtracted
limit of Volume law §4 and the **unsubtracted** identity
\[
 \frac{z^4}{V^4}\left(\frac{R_2}{R_0}-\frac{R_1^2}{2R_0^2}\right)
                      \longrightarrow -\frac{\xi^2}{12}              \tag{2}
\]
hold also at $\xi=0$. The value of $\xi$ and the bound $c=o(V)$
are separate questions.

## 2. A bound for the slope of a spatially averaged pair

Use the real mass $B=(S+\overline S)/2$ with no smearing for
the moment. Write $C_L(t,y)$ for the point pair at displacement
$(t,y)$, $y$ in the transverse three-torus. We can average over
coordinate sign changes throughout this argument. All integrals
we compare have even kernels in each variable. The pair is
periodic since both marks are even. Use the point representatives
of Separated regularity (1).

Let $K$ be a smooth nonnegative transverse probability density,
the autocorrelation of a real smooth profile, even in each
coordinate, with $\|K\|_\infty\le A R^{-3}$ for $1\ll R\le L$.
We allow constant factors in any of its coordinates. For
$0<t<L$ put
\[
                     F(t)=\int K(y)C_L(t,y)\,dy .
\]
Reflection positivity gives $[F(t_i+t_j)]_{ij}\ge0$ for
$0<t_i<L/2$. Indeed use the profile giving $K$ at those times,
reflect a copy on the other side, and approximate the time
slices by narrow bumps. The limit is legitimate on the compact
separated slab for every fixed period. The real mass reflects
into itself, and time symmetry follows from exchange and
translation after transverse integration. Thus averaging over
coordinate signs does not change this matrix.

Taking an order $l$ difference on each index near $t/2$ and
dividing by the step to power $2l$ proves $F^{(2l)}(t)\ge0$.
Odd derivatives vanish at $L/2$ and are increasing, so they
are nonpositive on the first half. For $D=-F'$,
\[
           (-1)^l D^{(l)}(t)\ge0\qquad (0<t<L/2,\quad l\ge0).        \tag{3}
\]
For every $0<\epsilon<1$ and every fixed $g>0$ we claim
\[
                         0\le D(g)\le C R^{-3+\epsilon}.             \tag{4}
\]
The constant may depend on $\epsilon,g,A$. In fact take
$h=R^{-\alpha}$, and any fixed integer $m$ with $mh<g<L/2$.
Writing $T$ for shift by $h$, (3) gives
\[
 \begin{aligned}
 D(g)\le D(h)
   &\le \sum_{j=1}^m(-1)^{j-1}\binom mj D(jh)\\
   &=\sum_{l=0}^{m-1}(1-T)^l D(h).
 \end{aligned}                                                       \tag{5}
\]
Each term on the last line is nonnegative by integrating the
signed derivative over an $l$-cube. The formula only samples
strictly positive times, so it never differentiates a contact.

To bound the signed sum, split **after** using positivity.
On $|y|_{\rm per}\le1$ Separated regularity (1) bounds each
integrand by $C h^{-K_1}$. The contribution with the density
is at most $C_m R^{-3}h^{-K_1}$. On the complement the
sign-averaged integrand $-\partial_t C_L(t,y)$ vanishes at
zero and has all its first $m$ derivatives bounded uniformly
for $0\le t\le mh$. The sum in (5) extrapolates its value
at zero with error $O_m(h^m)$, by the same difference formula
now starting at zero. The integrated error has the same bound.
Take $\alpha>0$ with $\alpha K_1<\epsilon$ and then $m\alpha>3$.
This proves (4). The order determining $K_1$ is kept fixed
when $m$ increases.

The short-time cusp of a generic positive trace on a circle
can extend over the entire spatial section. Such a trace would
not have the uniform off-diagonal regularity used on the
complement. In dimension four the factor $R^{-3}$ from the
remaining part pays for a time interval of length comparable
to $R$.

## 3. Doubling a window

Let $C_L^*$ be $C_L$ multiplied by a smooth sign-invariant cutoff
which is zero inside distance $1/4$ and one outside distance $1/2$,
with bounded derivatives of each fixed order. Define $F^*$ by
the same integral. This choice changes only a bounded physical
region and prescribes no extension of the microscopic pair.

We have uniformly for $|t|_{\rm per}\le c_0 R$, with any fixed
$c_0$,
\[
               |F^*(t)-F(1)|\le C R^{-2+\epsilon}.                  \tag{6}
\]
To verify it, reduce to $0\le t\le L/2$. Choose $\alpha$ above
small enough also for $\alpha K_0<\epsilon$ with $K_0$ of
Separated regularity (1) at order zero. For $h\le t\le L/2$
the proof of (5) already gave $D(h)\le C R^{-3+\epsilon}$,
which bounds the slope everywhere on that interval. Replacing
$F(t)$ by $F^*(t)$ there costs at most $C R^{-3}h^{-K_0}$ by
the transverse volume bound. For $0\le t<h$, interpolate $F^*$
at the $m$ nodes $jh$ of (5). The sum of the absolute values
of the interpolation weights on this interval is bounded by
a constant depending only on $m$ by rescaling. Their sum is
one. The remainder is $O_m(h^m)$ since the cutoff pair has
uniformly bounded derivatives of each fixed order. This proves
(6) for $R$ sufficiently large. The constants are independent
of the other three smearing lengths in the indicated range.

Fix an even nonnegative smooth probability bump of radius $1/16$
on the line. Let $k_R$ be the autocorrelation of its normalized
dilation by $R$, periodized, and let $A_L(R)$ be the integral of
$C_L^*$ against $\prod_{i=1}^4 k_R(z_i)$. Double one length at a
time, keeping the other three at either $R$ or $2R$. Their product
is an allowed $K$. By (6) the two integrals in the changing
coordinate differ by at most $C R^{-2+\epsilon}$ since their
densities have equal integral. Continue up to the first scale
in $(L/2,L]$. There replace each density by $1/L$ one at a time.
These are also autocorrelations, and (6) holds over the whole
circle at this scale. Summation of the geometric series gives
\[
 \left| A_L(R)-\frac1{L^4}\int_{\mathbb T_L^4} C_L^*(z)\,dz\right|
                     \le C_\epsilon R^{-2+\epsilon}
                     \qquad(R_0\le R\le L).                         \tag{7}
\]
Only the comparison to the mean at the **same period** has
this rate. No rate of convergence of the mean in $L$ follows.

## 4. The two ends of the comparison

First hold $R$ fixed and pass to four-space in $A_L(R)$ by
Separated regularity. Its limit tends to $\xi$ as $R$ grows.
Indeed for each nonzero displacement in the unit window choose
a nonzero coordinate for time. The corresponding separation
after dilation tends to infinity. With fixed heat margins on
both point fields, the non-vacuum part is bounded by the product
of a fixed vector norm and a norm tending to zero under heat
evolution, uniformly in the transverse translation by unitarity
and commutation. One obtains those vectors by the point bound
[Energy norm (6)](../overlap_adjoint_20261205/overlap_schedule_expansion_operators_dec27.md)
on the vacuum. The vacuum term is the integral of $v^2=\xi$
by [Neutral test §2](neutral-test.md), since the scalar
compression at a point is the same as in unit-integral smearing
by translation invariance. Uniform boundedness after the cutoff
permits dominated convergence in the unit window. Equation (7)
now gives convergence of the full mean to $\xi$.

To identify this mean with $J_1$, smear both arguments with
the fixed radial bump of One neutral pair. Its autocorrelation
has integral one, so the mean of the convolution is unchanged.
Outside a fixed larger ball the convolution is the actual
separated smooth real pair. The bounded remaining part costs
$O(1/V)$ in the mean. Increase the fixed exclusion distance in
$J_1$ to include this ball by Volume law §3. For times at
circular distance at least $\delta L$ from zero one can
replace both real marks by chiral ones uniformly by
[Slab moments §3](slab-moments.md). On the remaining separated
part both readings are uniformly bounded by (1) of Separated
regularity or Volume law §2. Its normalized measure is at most
$2\delta$. Let $\delta$ decrease after the ordered limits.
The reduction from the finite-cutoff $J_1$ to the continuum
integral at each fixed period uses the compact family of
translates and the fixed-period seminorms of Volume law §2.

Thus $J_1\to\xi$. One neutral pair (2) proves (1) and its
uniform time-separated version. Volume law (3) and §4 then
give (2), even for unbounded $c/V$ since the scalar term
cancels in the logarithm at the same regulator.

[Checks](test_np_transport_bound.py) cover the profile cancellation,
the signs and extrapolation in (5), the short interval in (6)
and the dimensional dependence of (7).
