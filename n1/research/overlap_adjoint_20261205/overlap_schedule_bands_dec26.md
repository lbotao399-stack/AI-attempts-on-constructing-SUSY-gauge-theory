# The adjoint spin projection along an increasing sequence of smoothing orders

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **f921a940c3442c5042eb2b6dbcf6a66bef1e00b7**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Definition 3.1, Theorem 8.1, §§16.1 and 48, and the smooth
comparison of (118.5), (118.12) with Lemma 119.2. The bare
measure and Ward choice are those of Common §1.

* [Fixed orders §§1–3](overlap_order_kernels_dec26.md)
  **2defd13a61842e148cf526e84dd05a93ce149c19**.
* [Bands §§1–3](overlap_occupied_bands_dec24.md)
  **f7332454fb005e30cec2a97a8cb97eaced2631b5**.
* [Ends §§1–3](overlap_occupied_ends_dec24.md)
  **3c27ff60b3809220492baf75556549295d15ff1b**.
* [Rectangular (1)–(8)](overlap_occupied_determinant_dec24.md)
  **99ccc444c8cc938df7160bc6f07061d8c77ef898**.
* [Curved pairs §§1–4](overlap_occupied_curvature_dec24.md)
  **c538a7143c6f641ae5ad171ee5424b01d4a746b8**.
* [Repair §§1–3](overlap_occupied_repair_dec24.md)
  **675aca93ccc4f06c717cfcd21657901feff34368**.
* [Signed transfer §§1–3](overlap_spin_repair_dec25.md)
  **6bf8084a4db06129c35acf754e2be2dc60282466**.
* [Fields (2)–(7)](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**.
* [Common §1](overlap_order_common_dec26.md)
  **c52916b3d8e57018f014a0f874db2deba93bd059**.

## 1. The history

Use one adjoint Majorana with the original overlap operator,
mass zero, spin antiperiodic on all four axes, periodic links
and trivial center background. Only auxiliary integrations
will be changed here. After all finer insertions the action
of the rectangular column leaves the filled-plus bra fixed,
by Rectangular (2), on every input vector including those of
zero vacuum coefficient. The observed ternary kernel, original
source order and saturated coefficients are retained.

Use the scale convention of November Definition 3.1. The
spacing at level $s$ is $a_s$, the finest level is $N$,
and
$$
 L_s=a_{s-1}/a_s,\qquad M_{s,u}=a_s/a_u\quad(s\le u),\qquad
 M=M_{s,N}.
$$
The $L_s$ are powers of three at least three. Let $J_s\ge6$
be the smoothing index of the gauge prediction at step
$s\to s-1$, with $0\le J_{s+1}-J_s\le1$. Use $J_0$ for the
quadratic data at zero. Use the column of Fixed orders §1
with $m_s=J_s-1$ centered boxes at that step. The column
acts at zero field with normalization $L_s^{3/2}$ times
the convolution of probability weights. At real links use
the indicated adjoint transport with the spin sign, averaged
over coordinate orders along the total displacement.

**Proposition.** At level $s$ the projection of Bands (3)
with the multiplier in (1) below has an analytic strip of
positive width and a bound there depending only on $J_s$.
Its value and differential at zero are those of Fixed
orders (1). The index and reality conclusions of Bands §3
hold on a sufficiently small auxiliary collar depending
only on $J_s$. At the step $s\to s-1$, the bounds for the
flat inverse, the open ends and the differences of the
ends in Fields (7) through $J_s-2$ hold with constants
fixed before $L_s$, using the data at $J_s$ and its
neighbors. This includes arbitrarily many finer steps of
higher order. The two compatible curved arguments admit
the estimates of Fixed orders §3 with the current step
parameters and the displacement restriction of §4 below.

## 2. The exact filter

Use $h_M(q),k(q),\omega(q),\Gamma,\gamma_\mu$ of Bands
(2)–(3). In particular $h_M$ is the multiplier of one
centered probability box on the four axes. Denote the
product of the scalar filters acting down to $s$ by
$H_{s,N}(q)$. The symbol $H$ of Bands (5) will be written
out separately. For a centered momentum $p$ at $s$ put
$q_r=(p+2\pi r)/M$. Then
$$
 \begin{split}
 H_{s,N}(q)&=
 \prod_{\substack{s<t\le N\\\mathrm{steps}}}
                h_{L_t}(M_{t,N}q)^{m_t},\\
 v_{s,N}(p)&=\frac1M
    \sum_{\substack{r\in(\mathbb Z/M)^4\\\mathrm{aliases}}}
 H_{s,N}(q_r)^2\,\frac{\sin q_r}{\omega(q_r)+k(q_r)} .
 \end{split}                                                        \tag{1}
$$
At $s=N$ the filter is one. The projections and graphs
$P_{s,N}$ and $X_{s,N}$ are given by Bands (3) and its
graph formula with this vector. In particular at $N$
this gives the original free Wilson projection. On
grouping aliases at the next step one obtains, on the
punctured real momentum torus, with $L=L_s$,
$$
 X_{s-1,N}(p)=
 \sum_{\substack{l\in(\mathbb Z/L)^4\\\mathrm{aliases}}}
 \left|L^{-1/2}h_L((p+2\pi l)/L)^{m_s}\right|^2
             X_{s,N}((p+2\pi l)/L).
                                                                    \tag{2}
$$
Indeed the index in the full sum is $r=l+Lr'$ for
the inner alias $r'$. Its normalization is $1/(LM)$,
and $h_L$ is periodic since $L$ is odd. Thus the two
projections are exactly those required in Ends (1).
In general using $h_M^{m_s}$ on the input and
$h_{LM}^{m_s}$ on the output at every step would
give inconsistent projections at the joints.

For $s<N$ the box identity $h_{uv}(q)=h_u(vq)h_v(q)$
gives a second representation
$$
 H_{s,N}(q)=h_M(q)^{m_{s+1}}
     \prod_{\substack{s+2\le t\le N\\\mathrm{steps}}}
       h_{M_{t-1,N}}(q)^{m_t-m_{t-1}} .                            \tag{3}
$$
This follows by counting the multiplicity of each single
step in the product. To bound the extra factors on the
complex strip use the finite Fourier sum. At $q_r$ their
product has modulus at most
$$
 \exp\left(\frac{|\operatorname{Im}p|_1}{2}
 \sum_{\substack{s+2\le t\le N\\\mathrm{steps}}}
        \frac{m_t-m_{t-1}}{M_{s,t-1}}\right)
 \le \exp(|\operatorname{Im}p|_1/4).
                                                                    \tag{4}
$$
The last sum is bounded by the geometric series with
first term $1/3$ and ratio $1/3$. Keeping one copy
of $h_M$ and bounding the rest by the finite sums,
on a fixed small strip we obtain
$$
  |H_{s,N}(q_r)|
   \le C_{J_s}
           \prod_{\substack{1\le\mu\le4\\\mathrm{axes}}}
                       (1+|r_\mu|)^{-1}.
                                                                    \tag{5}
$$
Here one uses $m_{s+1}\le J_s$ and the centered
denominator sine estimate of Bands §2. At $p=0$
the principal factor equals one. Evenness and
Cauchy estimates on a smaller strip bound its
difference from one by $C_{J_s}|p|^2$ near zero.
There is no lower bound required for a product
of an increasing number of alias multipliers
away from the origin.

## 3. Pole, rank and open ends

In (1) let $u$ be the nonprincipal sum including
$1/M$. For those terms $M|\operatorname{Re}q_r|\ge\pi$
on the real centered cube, with the same bound on
real parts on its strip, before any shift by a full
period. Taking centered representatives gives the
same lower bound in at least one coordinate. The
cone estimate of Bands §2 and (5) give
$$
 |u|\le C_{J_s}
 \sum_{\substack{r\in\mathbb Z^4\\\mathrm{aliases}}}
 \prod_{\substack{1\le\mu\le4\\\mathrm{axes}}}(1+|r_\mu|)^{-2}.
$$
The series converges, also providing derivative bounds
by reduction of the strip. Use $q=p/M$,
$d=M\sin q$, $D=M^2(\omega(q)+k(q))$, and
$A=H_{s,N}(q)^2$ in the removal of the principal pole.
Thus $v=u+Ad/D$. With the Euclidean bilinear dot
product on momenta, the denominator after removal is
$$
 D(1+u\cdot u)+2A d\cdot u+A^2(\omega(q)-k(q)).
$$
It equals two at zero and is at least $D$ on the
punctured real cube, since it equals $D(1+v\cdot v)$
there. The uniform analytic bounds of Bands (5)
now apply, with constants at $J_s$. In particular
the continuation has
$$
 P_{s,N}(0)=P_-,\qquad
 \partial_\mu P_{s,N}(0)=\mathrm i\Gamma\gamma_\mu/2 ,
 \qquad
 \left|v_{s,N}(p)-\frac{2p}{|p|^2}\right|\le C_{J_s}
                                                                    \tag{6}
$$
in the last inequality for small nonzero real $p$.
The strips fit across faces by periodicity of (1).
These bounds include $M=1$, where $u=0$.

The homotopy in Bands §3 uses precisely (6),
derivative bounds away from the pole and evenness
of the scalar multipliers. In detail choose the
small ball in that proof using the constants at
$J_s$, cut both real graph vectors off outside
the ball, and interpolate the five coefficients
of the two involutions by a normalized straight
segment. On the inner ball both are close to
$-\Gamma$. On the annulus the two graph vectors
before a common nonnegative cutoff have positive
dot product by (6), hence the involutions stay
uniformly away from opposite points. Outside
they both equal $\Gamma$ after cutoff. The path
has bounded derivatives of all fixed orders.
The second absolute Fourier moments pay the
plaquette commutators uniformly. With the same
last interpolation to the Wilson matrix as in
Bands §3, this gives equality of the ranks on
the same auxiliary lattice and the congruence
modulo four there. At width one retain the
original Wilson gap on the physical collar.
The even centered filter, the real transport
and the lifted seam signs preserve the paired
and signed symmetries of that section.

For the step $s\to s-1$ use $q_l=(p+2\pi l)/L$
and $t_l=L^{-1/2}h_L(q_l)^{m_s}$ as in (2).
The full finer filter does not occur in $t_l$.
At fixed $j=J_s$ we therefore have
$$
 |t_0|\ge c_j L^{-1/2},\qquad
 |t_l|\le C_j L^{-1/2}
        \prod_{\substack{1\le\mu\le4\\\mathrm{axes}}}
                       (1+|l_\mu|)^{-m_s},\qquad
 \|X_{s,N}(q_l)\|\le C_j L/|l|\quad(l\ne0).
$$
The last inequality uses the conical estimate as
in Bands §2 with (5), since the imaginary part
of $q_l$ has the factor $L^{-1}$. The remaining
real principal estimate is $C_j L/|p|$.
With (2), the solve in Ends (3) thus costs
$C_j L$ including at zero by continuity of the
fixed-space Gram matrices.

Let $E$ be either open column of Ends §2, with
its coarse projection. For the principal term
use (2) multiplied by the projection, solving
for the principal product as in Ends (6).
The nonprincipal sum costs $C_j$, and division
by the continued $|t_0|^2$ costs $C_j L$ on
a decreased strip. The reflected identity
gives the other end. This proves on that strip
$$
 \|E_l(p)\|\le
  \frac{C_j\sqrt L}{1+|l|}
  \prod_{\substack{1\le\mu\le4\\\mathrm{axes}}}
                         (1+|l_\mu|)^{-m_s}.                       \tag{7}
$$
A fine difference of order $i$ costs at most
$C_j(1+|l|)^i/L^i$. For $1\le i\le j-2$,
$m_s-i+1\ge2$, so the sum in absolute value
converges uniformly on expanding the remaining
power along the largest coordinate. For $i=0$
drop the denominator. The inverse alias factor
is $L^{-2}$. Contour shift in the position
kernel gives the exponential sums
$C_j L^{-3/2-i}$ at a rate fixed before $L$,
also across cell boundaries. The reverse sum
costs at most $L^4$ times this bound. The
nonprincipal factors vanish to order at least
$m_s$. The principal end on its band at zero
has its factor $\sqrt L$ by (2) and Ends (6).
Differentiating on the lifted plane waves gives
the polynomial test assertion of Fields Lemma 3
at every $D\le j$. The gauge columns use
Theorem 8.1 for the actual history. Both
statements apply to one step even at a change
of smoothing index.

## 4. Curved comparison at a change of order

Use the arguments of Curved pairs §1, for the
column at $s$ with input projection $P_{s,N}$
and output projection $P_{s-1,N}$. Set
$D\le J_s$, $P=D-2$ for the moment order
and prescribe $R\ge D+1$ link derivatives.
Here $P$ without indices denotes an integer.
Both strip estimates are available before $L$.
For a fixed fine endpoint the sum of the scalar
path weights is $L^{-5/2}$, because the first
box is uniform modulo $L$ and independent
convolution preserves that law. For a coarse
endpoint it is $L^{3/2}$. The paths have length
at most $2m_s(L-1)$. Consequently the proof
of Fixed orders (4)–(5) applies with the same
powers. In particular the two Gram gaps follow
from the solve after (6), all inverse errors
cost at most $C_j\delta L^{82}$, and with
$P$ endpoint moments the open errors cost at
most $C_j\delta L^{180+3P}$ at a positive rate
for the undisturbed graph. The parameter
$\delta$ bounds the plaquette and pair errors
and the change of wave. Take
$\delta\le c_j L^{-(200+3P+D)}$. Only a
single changed column and the two projections
are involved in these counts. No sorting of
a path across all the finer grids is involved.

For a stationary graph displacement use its
own positive length rate, possibly smaller.
As in Fixed orders §3 work below both rates,
with the additional submultiplicative moment
weight on coarse endpoint distance. The two
zero-displacement resolvents on the contours
and gap intervals have finite bounds there.
For graph norm at most one the change of a
Gram matrix is bounded by a fixed constant
times that norm, by its degree-two expression.
Take the cap small enough that the resolvent
series has ratio at most $1/2$ and the extra
change in both ends is at most $L^{-20-D}$.
The differentiated series through $R+2$
converge at any strictly smaller rate by
Fixed orders (6), paying the path factors
$(1+d)^{(P+1)(R+2)}$ on length $d$. The
derivative assertions require the corresponding
smooth input bounds, and apply on the specified
branches. Inactive or failed tests are retained
with their own read sets.

For a finite set of adjacent step requirements
take the minimum of their positive caps at each
shared argument. Repair §§1–3 and Signed transfer
§§1–3 allow the smaller repair and clipping
radii. In particular for the pair test use
$\eta+8d_0$ and $2Ld_0$ of Repair (2) below
the indicated caps. The radius of an inspected
neighborhood may increase with the step. The
proof needs the bound on the displacement at
the chosen rate before the cap is imposed.
It does not give this bound on an iterated
stationary history. That estimate is separate.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
