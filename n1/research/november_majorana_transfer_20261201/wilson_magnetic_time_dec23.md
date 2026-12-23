# Summation through physical time of the signed Wilson magnetic clover

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14
and C18 at D01–D04 and E10. Li Botao, operator. OpenAI Codex
GPT-6 /root, 23 December UTC. [Inputs](wilson_magnetic_time_target_dec23.md).
Use [transport](wilson_magnetic_transport_dec23.md),
[plane](wilson_magnetic_plane_dec23.md) and
[errors](wilson_magnetic_errors_dec23.md) with their physical
normalizations and mass and spin domains.

## 1. Conclusion at one spatial site

Let $p=ij'$ be a magnetic plane from plane §1. On a cube
with $Z_2/Z_1\le2$ these are **all three** spatial planes.
On the long cylinders through $|m|\le1/2592$ take $p=xy$
or $xz$. With the adjoint line $R_t$ along true time at
the spatial origin $o$, define
$$
  c_N(t)=\frac1{3g^2}
       \left\langle R_t F_p(t,o)\cdot F_p(0,o)\right\rangle .
$$
Time lags are read along the indicated short lift for
either sign. Use the infinite-lattice clover projection
$P^{\rm cl}$ of [raw contacts (1)](wilson_raw_contact_dec22.md),
with $c(t)=P^{\rm cl}_{p,p}(t,0)$. We prove
$$
  \boxed{\displaystyle
    \sum_{\substack{|t|\le N/2\\{\rm time\ lags}}}
                         |c_N(t)-c(t)|\longrightarrow0 .}          \tag{1}
$$
At the two lifts of the half period use their own paths.
The limiting total is
$$
 \sum_{t\in\mathbb Z\ {\rm lags}} c(t)
     =\int_{[-\pi,\pi]^3}
       \frac{\cos^2(p_i/2)\cos^2(p_{j'}/2)
              (4\sin^2(p_i/2)+4\sin^2(p_{j'}/2))}
            {\sum_{\alpha\ {\rm spatial\ axes}}4\sin^2(p_\alpha/2)}
                                       \frac{d^3 p}{(2\pi)^3}.      \tag{2}
$$
In (2) $p_\alpha$ are momentum coordinates. The integrand
is assigned zero at the origin. There is no division by a
configuration Pfaffian.

## 2. Time sum of the two local equations

For positive plaquettes of oriented plane $q$ let
$U_q=q_0 1-{\rm i}\boldsymbol q_q\cdot\sigma$ and
$\boldsymbol x_q=\boldsymbol q_q/\sqrt h$ as in
[growing pair §§1–2](wilson_growing_pair_dec22.md).
Fix any finite spatial displacement $y$. Follow the vertical
line at $o$ to time $t$, then any fixed spatial path to $y$
at that time. Let $R_{t,y}$ carry the far color back.
With $M=F_p(0,o)/g$ put
$$
       H_q(y)=\frac13\sum_{\substack{|t|\le b\\{\rm lags}}}
        \left\langle R_{t,y}\boldsymbol x_q(t,y)\cdot M\right\rangle
                \qquad(q\ \text{spatial}).
$$
In this proof $H$ depends on $N$ and need not be bounded
for every $q$. Write $d_s$ for the ordinary alternating
forward difference on the three spatial axes and $d_s^*$
for its counting adjoint. Let $J$ be the unit test at
plane $p$ averaged over the four positive faces based at
$0,-i,-j',-i-j'$, with weight $1/4$ each. We claim at
every fixed displacement
$$
            d_s H=o(1),\qquad
            d_s^* H=d_s^*J+o(1).                                  \tag{3}
$$

For the second identity take a positive spatial bond $e$
starting at $(t,y)$. In growing pair (3) take
$Y=R_{t,y}^{-1}M$. With $D_{e,\alpha}$ the left derivative
by $-{\rm i}\sigma_\alpha/2$ and
$S_{\rm f}=\lambda^T C D_W(m)\lambda/2$, that identity is
$$
 \frac13\langle(d_A^*\boldsymbol x)_e\cdot Y\rangle
 =\frac{\sqrt h}3\sum_{\alpha\ {\rm color\ metric}}
     \left\langle 2D_{e,\alpha}Y^\alpha
                         -Y^\alpha\,2D_{e,\alpha}S_{\rm f}\right\rangle .
$$
The subscript $A$ uses the four-dimensional adjoint shifts.
The sum over $|t|\le b$ has the following terms.

* A derivative on $M$ requires $t=0$. Each of the four oriented
  leaves gives its signed edge incidence times $1/4$ in
  the limit, with the color trace divided by three. In fact
  $F_p/g$ is the average of the four scaled imaginary
  quaternions, parallel transported to their common corner.
  The difference from identity of the closed derivative
  transport and the remainder of the quaternion velocity
  vanish in the fixed patch, as in growing pair §2.1.
  Derivatives of the short changes of base have an extra
  $\sqrt h$. This gives exactly $d_s^*J$.
* A derivative on $R_{t,y}^{-1}$ can only hit its fixed
  spatial end. After contracting the bond direction this
  gives an unscaled covariant adjoint at the vertical
  line, with the factor $\sqrt h$. Hits at repeated bonds
  are counted separately. The fermion term at that end is
  an ordered two-row insertion, since only the two oriented
  hops across $e$ vary. Contract with the transported
  color as above. Both sums vanish by errors (2), including
  the finitely many overlaps.
* Moving a spatial summand of $d_A^*$ to the prescribed
  neighbor path changes the endpoint by a bounded closed
  walk. Sort it in the fixed spatial patch. Every interchange
  gives an unscaled face difference times bounded transports,
  with a scaled face already present. Thus this error is
  $\sqrt h$ times a permitted column of errors (1).
  The sum vanishes by errors (2).
* The temporal part for this spatial bond is the signed
  difference of the two adjacent temporal faces transported
  to its start. Use the path through the vertical line at
  the corresponding face time on each. The change of path
  is confined to two adjoining times and fixed spatial
  steps. It has the same estimate by errors (2), also
  for the step crossing zero. The ordinary difference now
  telescopes, leaving two end readings at distance at least
  $b-1$. These vanish by the adjoint trace gap
  [energy (4)](wilson_electric_energy_dec22.md) or
  [cylinder (1)](wilson_electric_cylinder_dec23.md).
  In detail the fixed endpoint expansions cost a fixed
  power of $\beta$ in Schatten units, and the remaining
  adjoint propagation contributes at most $C e^{-c b/\beta}$.

This proves the second identity of (3). For the first use
the exact ordered cube of spatial plaquettes as in growing
pair §2.2. Its linear imaginary part is the oriented
boundary sum after choosing the cube paths. All other
terms contain at least two face differences and hence
give $\sqrt h$ times a fixed polynomial in scaled
differences after division by $\sqrt h$. Changing the cube
paths to the selected ones costs the same by the preceding
interchange argument. Their **integrated sums** vanish by
errors (2). In these path comparisons the remainder with
its open index at the vertical line is covariant. One may
keep each based loop difference as a matrix product with
its actual transports. No estimate on separate noncovariant
summands is needed.

## 3. The possible harmonic remainder

Let $D_s=d_s d_s^*+d_s^*d_s$ be the nonnegative scalar
spatial difference Laplacian on each component. The shift
operators on the infinite lattice commute, so (3) implies
$$
                   D_s H=d_s d_s^* J+o(1)                           \tag{4}
$$
pointwise. Restrict to the component $p$ **after** this
cancellation of the other components. Average that component
over the four displaced bases of its own clover. By the same
fixed rearrangements and errors (2), this replaces the
first field by $F_p/g$ in the selected spatial frame with
$o(1)$ error. Thus
$$
      A_N(y)=\frac1{3g^2}
          \sum_{\substack{|t|\le b\\{\rm lags}}}
           \langle R_{t,y}F_p(t,y)\cdot F_p(0,o)\rangle
$$
obeys (4) with the same four-point average on the right.
A particular solution is $A_\infty(y)$ given by the integral
in (2) with the extra factor $\exp({\rm i}p\cdot y)$.
Indeed the scalar Laplacian multiplier is the denominator
in (2), the diagonal of $d_s d_s^*$ is the sum of the two
directional squared differences, and the two reciprocal
clover averages give the two squared cosines. The multiplier
of $A_\infty$ is bounded. In particular $A_\infty$ is
square summable on $\mathbb Z^3$ by Plancherel.

Choose paths of length $|y|_1$, the sum of the three
absolute coordinate displacements. For each fixed $y$ the
values at all other fixed paths differ by $o(1)$ by errors
(2). By plane (3)–(4) and the geometric series on the
retained spectrum,
$$
           \limsup_N |A_N(y)|\le C(1+|y|_1).
$$
Indeed the two ends are magnetic multiplications, so one
uses the weighted pairing of $M_y$ with $M$ and its reverse
and discards the upper ratio range before summing. For
any real finitely supported $f$ on $y_i=0$, take one
spatial tree spanning that support. The corresponding
stronger bound is
$$
           \limsup_N\left|\sum_{y_i=0\ {\rm sites}}f(y) A_N(y)\right|
                            \le C\|f\|_2                            \tag{5}
$$
by (3) of plane. These two upper limits do not require
a uniform patch estimate at a growing displacement.

On any pointwise converging subsequence for this countable
array, the difference from $A_\infty$ is harmonic on
$\mathbb Z^3$ by (4) with at most linear growth. It is
affine. Indeed as a tempered sequence its Fourier distribution
is supported at the sole zero of the Laplacian symbol on
the torus. A distribution supported at a point is a finite
sum of derivatives of its delta, so the sequence is polynomial
and the growth bound applies. Each spatial coordinate reflection
preserves the thermal and spatial signs, with the same
reflection sign on the two clovers. The reflected spatial
path can be replaced by the selected one at vanishing error.
Thus the difference is even in every coordinate. Its
constant term is zero by (5), since averaging over a square
of side $D$ in $y_i=0$ costs $C/D$ and $A_\infty$ also
obeys that bound. This proves $A_N(y)\to A_\infty(y)$
at every fixed $y$, in particular $y=o$.

## 4. Positivity on the line

At $y=o$ every individual lag is nonnegative because
it is one third of the magnetic multiplication moment
in plane §3. At each fixed lag its limit is $c(t)$ by the
fixed-patch theorem, so those coefficients are nonnegative
as well. The finite sums of $c_N$ over $|t|\le b$ converge
to (2) by §3. This value equals the full sum of $c(t)$.
Indeed integrate the four-dimensional multiplier of raw
contacts (1) first in the spatial momenta. The resulting
function of the temporal momentum is continuous at zero
by bounded convergence off the single spatial zero.
Fejér means at zero therefore converge to (2). The
nonnegative lag coefficients give the same limit by
monotone convergence. Apply the same comparison at each
fixed truncation to obtain convergence in absolute lag
sum through $b$. For $b<|t|\le N/2$ the adjoint gap and
the fixed insertion cost bound the entire remaining finite
sum by $C N\beta e^{-cb/\beta}$. This proves (1).

There is also the precise spectral conclusion of
[electric tail (3)](wilson_electric_tail_dec22.md) for
this magnetic multiplication $M$. On
$1-\delta\le r\le1-\kappa h$, use
$$
       \frac1{1-r}\le
          \frac{2}{(1-\delta)^d}\sum_{\substack{d\le n\le b\\
                                                {\rm lags}}} r^n
$$
for any fixed $d\ge1$ once $N$ is large, since
$(1-\kappa h)^{b-d+1}\to0$. Take upper limits in $N$,
then let $\delta$ decrease to zero, then $d$ increase.
Equation (1) and summability of $c$ give zero. This
argument needs only the indicated component in (4), and
asserts no magnetic $yz$ result in the critical cylinder
domain.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
