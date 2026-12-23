# All six Wilson clovers with bounded endpoint paths and a long time stem

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana
C14 and C18 at D01–D04 and E10. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December UTC.
[Task and base](wilson_magnetic_time_target_dec23.md).
Use the cube with $Z_2/Z_1\le2$ and the long cylinders
in [transport §1](wilson_magnetic_transport_dec23.md),
including the full mass cap on the latter. Use the
original physical spin and signed normalization.

## 1. Uniform integrability after moving the root

Use [the restricted norm (3)](wilson_magnetic_plane_dec23.md)
with a common sufficiently small $\kappa>0$. For a column
$M$ in the one-adjoint sector call the required assertion
$$
 \limsup_N\|M\|_{-1}<\infty,\qquad
 \lim_{\delta\downarrow0}\limsup_N
                 \|\mathbf1_{\{r\ge1-\delta\}}M\|_{-1}=0 .          \tag{1}
$$
By [the time sum §4](wilson_magnetic_time_dec23.md) and
[the transverse extension §5](wilson_magnetic_pressure_dec23.md)
this holds for every magnetic clover $M=F_{ij'}(y)/g$ at
its own site $y$, with zero time width. For boundedness
use also plane (3) and the transverse line estimate.
Let $O$ be the adjoint multiplication transporting this
field along any fixed spatial path to the root $o$.
Then (1) holds for $OM$ as well.

First, the dual argument of plane §4, with $M$ replaced
by any column $A$ of transport (1) into the same adjoint
sector, gives
$$
           \limsup_N\|O A\|_{-1}
                         \le C(1+d)\limsup_N\|A\|_{-1},             \tag{2}
$$
where $d$ is the fixed path length and the upper limit on
the right is finite. Indeed the lower-ratio part costs
at most $2\|A\|_w^2$ in the squared norm, by the isometry,
and $\|A\|_w^2\le\|A\|_{-1}^2+\mathfrak e_N$ by the
one-adjoint upper-ratio estimate. For the remaining part
the cutoff trial and energy argument there uses only the
column bound and the displayed restricted norm of $A$.
The adjoint shift is now between the two sites. Write
$\mathcal R_y,\mathcal R_o$ for the two ratio actions.

For any fixed integer $K\ge1$ telescope before moving:
$$
 \begin{aligned}
    OM&=O\mathcal R_y^K M+(1-\mathcal R_o)O B_K
                      +(\mathcal R_o O-O\mathcal R_y)B_K,\\
    B_K&=\sum_{\substack{0\le k<K\\{\rm transfer\ steps}}}
                                              \mathcal R_y^k M .
 \end{aligned}                                                       \tag{3}
$$
All these columns satisfy transport (1) for fixed $K$.
The first term has full restricted norm tending to zero
as $K\to\infty$ after the cutoff upper limit. Indeed use
(2) and bound the squared norm before moving by
$(1-\epsilon)^{2K}\|M\|_{-1}^2+
 \|\mathbf1_{\{r\ge1-\epsilon\}}M\|_{-1}^2$
for any $0<\epsilon<1$. The second term on $r\ge1-\delta$
has restricted norm at most $\sqrt\delta\,\|B_K\|_w$
by its factor $1-r$. Here $\limsup_N\|B_K\|_w$ is finite
for each $K$.

For the last term use temporal gauge on the added step.
Its kernel contains $O(V)-O(U)$ for the spatial arrays
$U,V$ on the two sides. The adjoint restrictions agree
with the same full transfer acting before the final
contraction. The path multiplication commutes with the
respective spatial square roots. Telescoping either
orientation gives an unscaled temporal face difference,
since $V_e-U_e=(V_e U_e^{-1}-1)U_e$ and inverses use
the same identity on the reversed bond. Restoring the
time links simply inserts the parallel transports in
this formula. Consequently the last term is $\sqrt h$
times a fixed sum of columns of
[errors (1)](wilson_magnetic_errors_dec23.md), with the
scaled original clover and the extra scaled temporal
difference. The output is a single adjoint at $o$.
Its full restricted norm tends to zero including the
factor $\sqrt h$. This proves (1) for $OM$, taking the
cutoff limit, then $\delta$ down to zero, then $K$ to
infinity. The energy estimate (2) alone would not justify
this conclusion about small energy differences.

## 2. Mixed plane entries

Use the common vertical stem and a finite list of bounded
endpoint patterns in [electric time §2](wilson_electric_time_dec22.md),
blob **cfbb7246ce92607845c02028c6148a2a1bee081a**.
This includes the actual interleaved ternary paths on the
restriction to bounded spatial offsets. Take any two ordered
coordinate planes $p,q$ with their four original leaves.
Use the transports $R_{t,x}$ back to the common root.
On any lifted interval of at most $N/2$ true time sites
and at offsets in a fixed finite set we have
$$
 \boxed{\displaystyle
 \max_{t,x,y,p,q}
   \sum_{t'\ {\rm interval\ sites}}
 \left|
 \frac{\langle R_{t,x}F_p(t,x)\cdot R_{t',y}F_q(t',y)\rangle}{3g^2}
              -P^{\rm cl}_{p,q}(t-t',x-y)
 \right|\longrightarrow0 .}                                         \tag{4}
$$
Here $P^{\rm cl}$ is the infinite-lattice projection with the
clover factors of [raw contact (1)](wilson_raw_contact_dec22.md).
The maximum is over the stated labels and positions.
The conclusion also holds with the two arguments exchanged.

To prove this, put both patterns in their intervals of
fixed padding $L$ as in electric time §2. For a magnetic
marker at time $t$ use a fixed spatial path on that time
slice to $o$ and the vertical line from there to the end
facing the gap. Any difference from its prescribed endpoint
path is, after sorting that fixed closed walk, $\sqrt h$
times a fixed sum of columns of errors (1). Their
contribution to the restricted norm tends to zero.
The main column is $\mathcal R_o^L OM$ with the neutral
padding canceled, so it satisfies (1). The reflected endpoint
has the same argument. For an electric marker use electric
time (2)–(3) with [the electric tail (3)](wilson_electric_tail_dec22.md)
and [the cylindrical input §5](wilson_electric_hierarchy_dec23.md).
In either case the ordinary norms stay bounded by the
fixed-patch estimate.

Thus electric time (4) for disjoint intervals is an
inner product with the intervening ratio power for either
plane choice. For $k\ge K$ on $r\le1-\delta$ the absolute
sum is bounded by $C(1-\delta)^K/\delta$. On
$1-\delta\le r\le1-\kappa h$ use Cauchy–Schwarz with the
two restricted norms in (1) after the geometric sum.
Above this range discard the exponentially small moments
through $N/2$ before dividing by any energy difference.
There are only finitely many patterns. Fixed lags, including
all overlaps, give the stated projection by the joint
gauge patch limit with unscaled paths set to identity.
The same tail argument on finite lag intervals gives the
summable tails of the limiting entries. This proves (4)
and, by the row and column sum inequality, convergence in
counting operator norm at any fixed spatial aperture.

## 3. The physical-time contact matrix

For the cell of time side $b$ divide the double sum in
$t,t'$ by $b$. Using (4), the lag multiplicity is
$(1-|t-t'|/b)_+$. At relative spatial displacement $x-y$
the answer is the spatial Fourier coefficient at $x-y$ of
the following matrix. For spatial momentum components
$k_i$ put $\widehat k_i=2\sin(k_i/2)$, $c_i=\cos(k_i/2)$,
$u=\sum_{i\ {\rm spatial\ axes}}\widehat k_i^2$.
Use $\Pi$ of raw contact (1) at the four-vector
$(0,\widehat k)$ with its given Euclidean metric.
For oriented positive planes,
$$
 \begin{aligned}
  (0i,0j')&:\quad \sin k_i\sin k_{j'}/u,\\
  (0i,j'l)&:\quad 0,\\
  (ij',lm)&:\quad c_i c_{j'} c_l c_m
                                      \Pi_{ij',lm}(0,\widehat k).
 \end{aligned}                                                       \tag{5}
$$
Use value zero when $u=0$. The normalized integration
measure is $d^3k/(2\pi)^3$. This follows from continuity
of the spatial integral at zero temporal frequency by
bounded convergence, as in the proof of time (2).
The mixed electric–magnetic entries vanish **after**
summation, even at a nonzero fixed spatial displacement.

On a common spatial aperture $[0,D)^3$ average both
offsets with total factor $D^{-3}$. The resulting matrix
is diagonal on the six positive planes. Each off-diagonal
spatial term is odd in an axis occurring once. For each
diagonal electric entry the bounds are
$1/3-1/(2D)\le K_D(0i,0i)\le1/3$ by
[electric hierarchy (1)–(2)](wilson_electric_hierarchy_dec23.md).
For a magnetic entry they are
$$
        \boxed{\displaystyle
        2/3-1/D\le K_D(ij',ij')\le 2/3 .}                           \tag{6}
$$
Indeed the probability density relative to the normalized
measure is $D^{-3}|\sum_{x\in[0,D)^3\ {\rm offsets}}
 e^{\mathrm i k\cdot x}|^2$. By permutation symmetry
$(\widehat k_i^2+\widehat k_{j'}^2)/u$ has mean $2/3$.
The loss from $1-c_i^2c_{j'}^2$ is at most the sum of
the means of $\sin^2(k_i/2)$ and $\sin^2(k_{j'}/2)$,
each $1/(2D)$ by counting adjacent offsets. The order
of limits is the cutoff first and the aperture second.
These are the zero-temporal-frequency coefficients.
A four-dimensional cube of equal, jointly increasing
apertures has a different counting projection. No limit
uniform over those growing interleaved paths is asserted.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
