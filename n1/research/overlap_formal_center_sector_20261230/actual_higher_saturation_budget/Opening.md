# A local spectral condition for opening the first two deletions

Original adjoint overlap D11, [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655),
operator Renko6626, OpenAI Codex. This is a paper estimate. It bounds a
weighted part of the true gauge integral and gives a **sufficient**
condition on the remaining part. The condition is open.

The new bound counts only those spectral bands which carry enough
mass near a link to compete with the line being opened. A large number
of spatially spread spectator modes may cost nothing in this count.
The comparison allows a separate opening scale at each link and field.
A simultaneous Hilbert–Schmidt estimate controls changes of local
band masses. The resulting endpoint weights give (O6). In odd parity
the surviving zero pair gives the separate estimate (O12), without
any spectral count. Section 7 treats correlated left and right densities.

## 1. Inputs and question

Use main `2132234d97c878a75827fbc268fe8642d228f42d`,
[F anchors](../../overlap_d11_nonexact_center_flux_20261226/anchors.md)
3–52, [F sources](../../overlap_d11_nonexact_center_flux_20261226/sources.md)
3–35, 176–220 and 307–343 and
[the original regulator](../../overlap_adjoint_20261205/overlap_spin_regulator_dec25.md)
44–65. Use also the independent local lane
`n1/research/overlap_formal_center_sector_20261230/first_quartet_integral`
at commit `4f99f0a73f2802cf541fdeafbdfb56ce7f72b9bf`,
lane tree `5ce2eb227970ebabd9884a6bcc16e8bf2a0f952e`. Here **Q** refers to
that lane. The precise inputs are Q/local.md (L1),(L2),(L4)–(L6)
and Q/averages.md (A1)–(A5). Compare Q/consequence.md (C1)–(C2),(C8).
These analytic lemmas and their inputs, including the represented
Wilson gap, are dependencies. The new argument does not use a pressure
lower bound, a spectral counting estimate or a mass extrapolation.

Use equal even four-AP sides, periodic fundamental $SU(2)$ links, the
closed binary background $B$ and the exact density
$g_B=\prod_f W_\beta((-1)^{B_f}U_f)$ with its smooth collar relative
to product probability Haar $dU$. Put $d\mu_B=g_B\,dU$.
Write $h=(b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23})\bmod 2$,
$r=h+2$, and use the positive Berezin exponent, one oriented
Majorana Pfaffian and
$$
 D=(1+\Gamma\operatorname{sign}H_W)/2,\quad
 C=\mathrm{spinJ}^{-1}\Gamma,\quad
 c_h=[m^h]\operatorname{Pf}(C[D+m(1-D)]),\quad
 z_h=\int c_h\,d\mu_B .
$$
Here $\sigma_i$ are the increasing singular values of $D$ counted
once per skew pair, $H_j=\prod_{i>j}\sigma_i$, $s=\sigma_r$.
Invoking the F index parity and spectral mass inputs, the first $h$
slots are zero and slots $h+1,h+2$ agree. In fact the excess zeros
come in pairs and each strict interior value occurs in pairs. Thus
$$
 c_h=H_h=s^2 H_r,\qquad H_{h+1}=sH_r.                              \tag{O1}
$$
These are undivided identities including rank loss. On the minimal
absolute index set $|\nu|=2h$ they follow already from Q (L1) and the
paired spectrum. Statements extending (O1) across all components
use the A09 parity input. We assume no strict positivity of $z_h$.
In odd parity $z_1$ is a first coefficient and the massless vacuum
is zero.

For a fixed small parameter $\lambda>0$ the scalar goals are
$$
 \lambda^j\int H_j\,d\mu_B\le C z_h,\qquad j=h+1,h+2.              \tag{O2}
$$
For example Q uses $\lambda=a(1+\log\beta)/\lfloor\beta^{1/12}\rfloor$
on its fixed-side logarithmic family. Our estimates allow other
deterministic scales. Restricting the left sides to the corresponding
low deletions only decreases them. These are sufficient scalar
budgets. F (16) retains the mixed exponential inside the same integral
and the ordinary atom with sign $(-a)^j\det Q_{\rm skew}$ multiplying
the selected determinant and the complementary product. This argument
does not exchange a physical insertion for a scalar equality.

## 2. Data from a single link

Work on
$\mathcal D=\{g_B H_r>0,\ |\nu|=2h,\ s<1/2\}$.
In Q/local 18–71, $F$ is the tall quaternionic restriction between
the positive Wilson and positive chiral spaces, from the smaller to
the larger, using the Wilson domain at equality. Use a fixed measurable
choice of its smallest right line $S$ and corresponding left space
$T$ including excess null directions. The remaining square block $G$
is invertible. Here $\nu=\operatorname{Tr}\Gamma(1-D)$ and $V=N^4$.
Both complex dimensions of the soft spaces are bounded,
$\dim_{\mathbb C}S=2$ and $\dim_{\mathbb C}T=2(h+1)$.
We identify subspaces with their orthogonal projections.

A mark $e$ specifies one positive link and one of three prescribed Lie
axes. Write $K_e=\exp(-\kappa\operatorname{dist}(\cdot,e))$ as in
Q (L2), $a_e=\|K_e S\|_{\rm HS}$ and $b_e=\|K_e T\|_{\rm HS}$,
using complex Hilbert–Schmidt norms. In particular
$\sum_e K_e^2\le C I$ and $\sum_e(a_e^2+b_e^2)\le C$. Use the scale
$R_e$ of (L2), with the variable-radius addition of Q/averages 65–83
when needed. It includes both local hard inverse norms and
$1+\sqrt\beta$. For a fixed finite menu of derivative orders take
the maximum $q_e$ of Q (A3), zero on unavailable marks. More explicitly
for order $p$ use
$$
 c_p\max_{1\le i\le p}
 \frac{\|Y_i\|^{(p+1)/(p+1-i)}}
      {(a_e b_e R_e^p)^{i/(p+1-i)}},
$$
where $Y_i$ is the $i$th Taylor coefficient of the transported Schur
column. All auxiliary constants below can be chosen uniformly over
this fixed menu.

The following is the precise one-link input. For $0<\tau\le q_e$,
$s\le\tau$, $\tau$ small enough, there is a signed interval starting
at zero in the right translation $U'=\Phi_{e,t}U$. A fixed positive
fraction of the interval satisfies
$$
 \begin{split}
 |t|R_e&\le c_*,\qquad
 g_B(U')c_h(U')\ge c\,g_B(U)H_r(U)\tau^2,\\
 \|K_e P'_\tau\|_{\rm HS}^2&\ge c_0 a_e^2 .                        \tag{O3}
 \end{split}
$$
Here $P'_\tau$ is the **endpoint** right singular projection of its
actual tall map onto $[\tau/L,L\tau]$. Use a common large fixed $L$.
This is (A4),(A5), (L6) and the favorable gauge direction of Q.
The endpoint transport between moving frames is included in (A5).
The event stays in the positive collar and the index is unchanged.
No independence under $\mu_B$ is needed.

## 3. Simultaneous comparison of right projections

Fix a deterministic subset $\mathcal W$ of a dyadic grid
$\{\tau_*2^{-i}:i=0,1,\ldots\}$ with $\tau_*$ sufficiently small.
It can be a singleton. For each $\theta\in\mathcal W$ define
$$
 P^g_\theta=\mathbf1_{[\theta/(2L),2L\theta]}(|G|)
$$
on the starting hard domain, extended by zero to the physical space.
At a single endpoint satisfying (O3), use $P'_\theta$ defined as there
for **all** grid values. We claim
$$
             \sum_{\theta\in\mathcal W}
                \|(1-P^g_\theta)P'_\theta\|_{\rm HS}^2\le C.          \tag{O4}
$$
The constant is independent of rank, spacings and grid size. The
wider initial intervals are important.

To prove this, work first in the fixed initial frame of Q/local 125–187.
Use the blocks $B_t,C_t,G_t$ there, with Schur column $Y_t$. Then
$$
 F_t=L_t\begin{pmatrix}Y_t&0\\0&G\end{pmatrix}R_t,\qquad
 L_t=\begin{pmatrix}1&B_tG_t^{-1}\\0&1\end{pmatrix}
             \operatorname{diag}(1,G_tG^{-1}),\qquad
 R_t=\begin{pmatrix}1&0\\G_t^{-1}C_t&1\end{pmatrix}.
$$
The outer factors and their inverses differ from identity by
$O(|t|R_e)$ in Hilbert–Schmidt norm. Indeed the diagonal difference
has this trace norm by (L5). The off-diagonal parts have bounded rank
at the soft end and operator norms $O(|t|R_e)$ there. Invert the
diagonal by its convergent series for small $c_*$.

For a rectangular map $E$ let
$\mathscr H(E)=\left(\begin{smallmatrix}0&E\\ E^\dagger&0\end{smallmatrix}\right)$
on left plus right spaces. Set $A=\mathscr H(\operatorname{diag}(Y_t,G))$,
$B'=\mathscr H(F_t)$ and $X=\operatorname{diag}(L_t,R_t^\dagger)$.
Then $B'=XAX^\dagger$. In orthonormal eigenbases $Aw=\alpha w$ and
$B'v=\gamma v$,
$$
 (\gamma-\alpha)\langle w,v\rangle
 =\gamma\langle w,(1-X^{-1})v\rangle+
     \alpha\langle w,(X^\dagger-1)v\rangle .
$$
If $|\gamma|\in[\theta/L,L\theta]$ while
$|\alpha|\notin[\theta/(2L),2L\theta]$, the absolute ratios of
both eigenvalues to their difference are at most two. Squaring and
summing over these pairs **and over $\theta$** costs
$C_L(\|1-X^{-1}\|_{\rm HS}^2+\|X^\dagger-1\|_{\rm HS}^2)$,
since any nonzero $|\gamma|$ belongs to a bounded number of the
endpoint intervals. This is exactly a bound on the sum of squared
projection overlaps from the narrow absolute bands of $B'$ to the
outside of the wide absolute bands of $A$. Squaring the two Hermitian
block matrices shows that the absolute bands split into left and right
singular projections. Keep just the right terms.

Removing $S$ entirely from the wide reference bands adds at most
$C_L\dim_{\mathbb C}S$ to the sum, by bounded overlap of the endpoint
projections. Finally the right frame is either fixed or moved by
Q/local's parallel transport $W(t)$. The latter satisfies
$\|W(t)-1\|_{\rm HS}\le C|t|$ by integrating the two-sided weighted
derivative bound in Q/local 133–154, using $\|K_e\|_{\rm HS}\le C$.
For the initial-frame endpoint projections $\widetilde P_\theta$,
$\sum_\theta\|(W(t)-1)\widetilde P_\theta\|_{\rm HS}^2
\le C_L\|W(t)-1\|_{\rm HS}^2$ by the same overlap. This proves (O4)
in the physical coordinates.

For marks $f$ and grid values $\theta$ write
$$
 X_{f,\theta}=\|K_f P'_\theta\|_{\rm HS}^2,\quad
 Y_{f,\theta}=\|K_f P^g_\theta\|_{\rm HS}^2 .
$$
Here $Y_{f,\theta}$ refers to a local hard projection, distinct from
the Schur column. Decomposing each endpoint projection with
$P^g_\theta$ and its complement gives
$$
 X_{f,\theta}\le2Y_{f,\theta}+2E_{f,\theta},\qquad
 E_{f,\theta}=\|K_f(1-P^g_\theta)P'_\theta\|_{\rm HS}^2,\quad
 \sum_{f,\theta}E_{f,\theta}\le C.                                 \tag{O5}
$$
The last bound follows from (O4) and $\sum_f K_f^2\le C I$.

## 4. Endpoint weights and the undivided inequality

At the start set
$$
 Q_e=\sup(\{0\}\cup\{\theta\in\mathcal W:\theta\le q_e\}),\qquad
 D_e=\sum_{f,\theta}Y_{f,\theta}
               \mathbf1_{Y_{f,\theta}\ge c_0 a_e^2/4}.
$$
All starting scores below are zero outside $\mathcal D$. For the
whole grid $Q_e\ge\tfrac12\min(q_e,\tau_*)$.
The new estimates are
$$
 \boxed{\displaystyle
 \int_{\mathcal D} H_r
    \sum_e\frac{a_e^2 Q_e^2}{(1+D_e)^2}\,d\mu_B\le C z_h,\qquad
 \int_{\mathcal D} H_r
    \sum_{e:D_e\le M}a_e^2 Q_e^2\,d\mu_B\le C(1+M)z_h .}             \tag{O6}
$$
The second holds for every deterministic $M\ge0$ with a common
constant. In the first one may use any fixed exponent $1+\epsilon$
in place of two, at cost depending on $\epsilon>0$.

For the proof, given the endpoint alone compute all $X_{f,\theta}$
there from its Wilson and chiral projections. Outside the positive
minimal-index set assign zero. For each positive entry let
$$
 T_{e,\tau}=\sum_{f,\theta:X_{f,\theta}\ge X_{e,\tau}}X_{f,\theta}.
$$
There are finitely many nonzero entries on a finite lattice, even for
the full grid, since the windows omit zero. These weights are Borel
by spectral calculus. Whenever (O3) holds at scale $\tau$ for mark
$e$, (O5) implies
$$
                         T_{e,\tau}\le C_1(1+D_e).                   \tag{O7}
$$
Indeed if $Y_{f,\theta}<c_0 a_e^2/4$ and $X_{f,\theta}\ge c_0a_e^2$,
then $X_{f,\theta}\le4E_{f,\theta}$. For all remaining entries use
(O5) directly and sum.

Summing only over positive entries in each row, choose either
endpoint weight
$$
 b'_e=\sum_\theta\frac{X_{e,\theta}}{(1+T_{e,\theta})^2},\qquad
 b'_e=\frac1{C_1(1+M)}
       \sum_{\theta:T_{e,\theta}\le C_1(1+M)}X_{e,\theta}.
$$
Both sum over $e$ to at most one. For the first, sort all entries
in decreasing order. Their cumulative sums, taken at the end of
each tie, are the respective $T$. The sum is bounded by the integral
of $(1+x)^{-2}$ on the positive half-line by right endpoint sums.
The same proof works for exponent $1+\epsilon$ with bound
$1/\epsilon$. For the second, the selected initial segment has total
mass at most the indicated cutoff, even at a tie.

Use Q/averages 12–62 (A1) on $f_e=(b'_e c_h g_B)^{1/2}$ with the
one-sided interval maximal operator $\mathcal M_e$ on that fixed
right-translation orbit, allowing either sign. It gives
$$
                   \int\sum_e(\mathcal M_e f_e)^2\,dU\le8z_h .
$$
For exponent $1+\epsilon$ use $8z_h/\epsilon$ in this display.
For $0<Q_e$ and $s\le Q_e$ use (O3) at $\tau=Q_e$, which is an
attained grid value. By (O7) the square of this maximal average is
bounded below, for the first choice, by
$c\,g_B H_r a_e^2 Q_e^2/(1+D_e)^2$. For the second it is at least
$c\,g_B H_r a_e^2 Q_e^2/(1+M)$ when $D_e\le M$. The good fraction
in (O3) is uniform. For $s>Q_e$ use $H_r Q_e^2\le c_h$ and
$\sum_e a_e^2\le C$ directly. Integrating proves (O6).
In particular neither the opening scale nor the starting soft line
needs to be recoverable at the endpoint. There is no summation
penalty over the grid.

## 5. A weaker input on spatially spread spectators

Put
$$
 w_{h+1}=\lambda^{h+1},\quad w_r=\lambda^{r/2},\quad
 B_{M,L'}(w)=\mathbf1_{\mathcal D}
       \sum_{e:D_e\le M,\ Q_e\ge L'w}a_e^2,\qquad L'\ge1 .
$$
For $j=h+1,r$ one has
$$
 \lambda^j\int_{s\le w_j} H_j B_{M,L'}(w_j)\,d\mu_B
                  \le C\frac{1+M}{(L')^2}z_h .                     \tag{O8}
$$
For $j=r$ use $\lambda^r=w_r^2$ in (O6). For $j=h+1$ use
$\lambda^{h+1}H_{h+1}=w_{h+1}sH_r\le w_{h+1}^2 H_r$ on the indicated
set. On $s>w_j$ both unweighted integrands $\lambda^j H_j$ are
at most $c_h$ by (O1).

Consequently the following lower estimate at the desired $j$ suffices
for (O2), with any fixed $\eta>0$ and deterministic choices of the
grid, $M$ and $L'$ that may vary with the cutoff. Assume
$$
 \int_{s\le w_j}H_j B_{M,L'}(w_j)\,d\mu_B
     \ \ge\ \eta\frac{1+M}{(L')^2}
                   \int_{s\le w_j} H_j\,d\mu_B .                  \tag{O9}
$$
The same proof applies with both integrals restricted to any
measurable part of the low region, for a bound on that part. This
permits combination with estimates on other pieces. At $h=1$ the
$h+1$ scale is $\lambda^2$ instead of $\lambda^{3/2}$ for $r$.
Moreover $H_{h+1}$ vanishes on the protected extra-kernel stratum.
At $r$ that stratum is included on the right of (O9), even though
its opening score is zero. It cannot simply be discarded.

Here is a concrete way to verify the *spectral* part of (O9) that
requires no bound on the total number of spectator lines. Use a
single scale $\mathcal W=\{L'w_j\}$ and a threshold $\xi>0$.
Choose the grid origin at $L'w_j$ below the opening cutoff.
If the hard band obeys
$$
       \sum_{f:Y_{f,L'w_j}\ge c_0\xi/4}Y_{f,L'w_j}\le M,           \tag{O10}
$$
all active marks with $a_e^2\ge\xi$ are eligible for $B_{M,L'}$.
In fact the active mass lost by this threshold is at most
$$
       \sum_{e:q_e\ge L'w_j,\ a_e^2<\xi}a_e^2
                    \le C\frac{\xi^2}{\beta(L'w_j)^2}.             \tag{O11}
$$
Indeed Q (A2)–(A3) imply $q_e\le C a_e b_e/\sqrt\beta$. On these marks
$a_e^2\le C a_e^4 b_e^2/[\beta(L'w_j)^2]$ and $\sum b_e^2\le C$.
For a fixed active mass floor one can take
$\xi=c_*'\sqrt\beta L'w_j$ for a sufficiently small fixed $c_*'$.

For example, if a hard band of quaternionic rank $m$ satisfies
$\sup_x\operatorname{tr}(P^g_{L'w_j})_{xx}\le C m/V$, each
$Y_{f,L'w_j}\le C' m/V$ by summability of $K_f^2$ over sites. Thus
$m=o(V\sqrt\beta L'w_j)$ gives (O10) with $M=0$ at the preceding
choice of $\xi$. With $d$ fixed, $V=N^4$, $L'=1$ and Q's
$\lambda$, the rank scales $V\sqrt\beta w_j$ are
$$
 \begin{array}{c|cc}
 & j=h+1 & j=h+2\\ \hline
 h=0 & d N^3\beta^{5/12}(1+\log\beta)
     & d N^3\beta^{5/12}(1+\log\beta)\\
 h=1 & d^2 N^2\beta^{1/3}(1+\log\beta)^2
     & d^{3/2}N^{5/2}\beta^{3/8}(1+\log\beta)^{3/2}
 \end{array}
$$
up to fixed factors. These scales grow. The assumption on the
diagonal is a sufficient example, **not** an estimate of it on the
gauge law. The actual test (O10) allows arbitrary localized
exceptions up to the displayed total mass.

In the opposite direction bounded annulus rank suffices for (O10)
at a bounded $M$, since $\sum_f Y_{f,\theta}\le C\operatorname{rank}
P^g_\theta$. The local test can therefore keep the old single-annulus
criterion with its constants adjusted to the chosen wider interval.
It can also be combined with Q (A6) or (L3) by adding their
nonnegative scores. In particular (O9) allows a vanishing tested
fraction of order $(1+M)/(L')^2$ when the available scale exceeds
the target. The improvement concerns the sufficient conditions.
No prevalence of responsive marks or spread of spectator modes on
the deleted measure is asserted. The pointwise obstructions of
Q/consequence 122–170 and 225–245 remain. No uniform bound on the
untested part of the true integral or on other flux sectors relative
to this one follows here.

## 6. A test with no spectator count in odd parity

At $h=1$, $r=3$, one left quaternionic line survives the opening.
We can charge it directly at the endpoint. In the starting left
space $T$ of quaternionic dimension two put
$$
 k_e=\inf_{v\in T,\ \|v\|=1}\|K_e v\|,
 \qquad \widehat q_e=\min(q_e,\tau_*) (k_e/b_e)^p ,
$$
using zero if $b_e=0$, and now taking $p$ to be the largest order
tested. We obtain
$$
                \boxed{\int_{\mathcal D} H_3
                       \sum_e k_e^2\widehat q_e^2\,d\mu_B
                         \le C_p z_1 .}                            \tag{O12}
$$
This does not require any information about the number or positions
of nearby singular values. The local hard inverse costs in $q_e$
remain. It favors marks seeing **both** lines of $T$ in independent
local directions.

To see the required radius dependence, take the order $p'\le p$ and
derivative $i\le p'$ attaining $q_e$ in Q (A3). In the interval proof
of Q/averages 115–145, the base length $T_0$ at scale $\tau\le q_e$
satisfies
$$
 T_0 R_e\le R_e(\tau/\|Y_i\|)^{1/i}
                    \le C_p (\tau/q_e)^{1/i}.
$$
The last step is (A2)–(A3), precisely the bound on the maximizing
derivative at $\tau=q_e$. Use $\tau=c_*'\widehat q_e$ for a sufficiently
small fixed $c_*'>0$. Then $T_0 R_e\le C_p(c_*')^{1/p} k_e/b_e$,
since $0\le k_e/b_e\le1$.

When $0<\tau$ and $s\le\tau$, at the good endpoints of (O3) the Schur
column has norm between positive constants times $\tau$. The hard
block is invertible and the left null space of $F_t$ is the graph
$$
   v\longmapsto (v,-(G_t^\dagger)^{-1} B_t^\dagger v),
                      \qquad v\in\ker Y_t^\dagger .
$$
The domain is one quaternionic line. For a unit $v$ there the hard
correction has norm at most $C|t|R_e b_e\le k_e/2$ by (L5) and the
scale just chosen. Thus the normalized graph vector has $K_e$ norm
at least $c k_e$. The same is true in endpoint coordinates by the
weighted transport bound Q (L4).

In the physical spaces the left null line of this injective tall
map is precisely the zero pair of $D(U')$. Indeed it is the unmatched
intersection of the larger projection range with the orthogonal
complement of the smaller. The reverse intersection is zero by
injectivity. This follows also by $D=QP+(1-Q)(1-P)$ for the chiral
and Wilson projections. Use
$b'_e(U')=\|K_e\Pi_{\ker D(U')}\|_{\rm HS}^2$ where the kernel
has complex dimension two and the index is minimal, zero elsewhere.
Its sum is bounded since $\sum K_e^2\le CI$. The endpoint weight
is intrinsic, even though the starting interval depends on the
two left lines. Apply (A1) and (O3) with this weight. Where $s>\tau$
pay by $s^2 H_3=c_1$ and $\sum k_e^2\le C$. This proves (O12),
including the constant $c_*'$ in the implied bound.

In particular (O8)–(O9) apply at $j=2,3$ in odd parity with $M=0$
if the score there is replaced by
$\mathbf1_{\mathcal D}\sum_{e:\widehat q_e\ge L'w_j} k_e^2$.
For a fixed lower bound on $k_e/b_e$, the response scale is within
fixed factors of $\min(q_e,\tau_*)$. If one left line is poorly seen
at the mark, (O6) remains available. No lower bound on this ratio,
on the gauge weight, or on $z_1$ is used in the inequality.

## 7. Joint left and right masses

There is also a two-sided version of (O6) for either parity. It can
be useful when the hard modes have concentrated but spatially
separated left and right densities. Use $X^R,Y^R$ as in (O5).
Define $X^L,Y^L$ by the corresponding narrow endpoint and wide
initial **left** singular bands, still excluding zero. Make the
following replacements in (O6) and its definitions. Take
$$
 a_e^2\longmapsto m_e=\min(a_e^2,b_e^2),\qquad
 Y_{f,\theta}\longmapsto \min(Y^R_{f,\theta},Y^L_{f,\theta}).
$$
One may decrease the fixed $c_0$ in $D_e$. The score in (O8)–(O9)
changes by the same rule. Here (O11) concerns the original right
score only.

To prove this, (O4)–(O5) hold on the left by the same dilation,
removing the bounded-dimensional left soft space $T$. Hence (O5)
holds for the minima with the two error arrays added. At the good
endpoints we have the additional estimate
$$
 X^L_{e,\tau}+\|K_e\Pi_{\ker (F_{\rm end})^\dagger}\|_{\rm HS}^2
                           \ge c b_e^2 .                            \tag{O13}
$$
Here $F_{\rm end}$ is the tall map in physical endpoint coordinates.
For the proof take a unit $v\in T$ with
$\|K_e v\|\ge b_e/\sqrt{2(h+1)}$ and
$v'=(v,-(G_t^\dagger)^{-1}B_t^\dagger v)$ in the initial frame.
Then $\|v'-v\|\le C|t|R_e b_e$ and
$\|F_t^\dagger v'\|=\|Y_t^\dagger v\|\le C\tau$.
Discard the left singular pieces above $L\tau$ and strictly between
zero and $\tau/L$. The high piece has norm at most $C/L$. For the
low positive piece $x=(x_s,x_g)$, elimination of the hard row gives
$\|Y_t^\dagger x_s\|\le C\|F_t^\dagger x\|\le C\tau/L$.
Thus the projection of $x_s$ onto the range of $Y_t$ has norm at
most $C/L$, since this is a single quaternionic column with norm
at least $c\tau$. Its component in $\ker Y_t^\dagger$ is at most
$C|t|R_e b_e$ by orthogonality of $x$ to the left null graph
in §6. In even parity that graph is zero.

For either discarded piece the hard row gives
$$
 \|K_e x_g\|\le C R_e(\tau+|t| b_e).
$$
Indeed $x_g=(G_t^\dagger)^{-1}((F_t^\dagger x)_g-B_t^\dagger x_s)$,
$\|B_t^\dagger\|\le C|t|b_e$ by (L4) and
$\|F_t^\dagger x\|\le C\tau$. The interval choice of Q/averages
115–127 gives $R_e\tau\le C T_0 R_e a_e b_e$. Hence the discarded
weighted norms together are at most $C(L^{-1}+T_0 R_e)b_e$, using
$\|K_e T\|\le b_e$ for the soft components. Choose $L$ large and
$T_0R_e$ small in the opening lemma and use parallel transport as
in (O3). The remaining space includes the null line if present.
This proves (O13).

Finally sort the positive minima $\min(X^R,X^L)$ in §4. To each
resulting weight $b'_e$ add **once per mark** the squared weighted
left kernel norm in (O13), taken only at minimal index with the tall
map injective. The additional sum over marks is bounded by $C h$.
At each opening either the kernel term alone pays $c b_e^2$, or the
positive left band pays $c b_e^2$ and (O3) gives the required lower
bound $c m_e$ on the minimum. This proves the asserted two-sided
estimate. Charging the persistent kernel separately avoids counting
the same line in arbitrarily many windows.

All three tests are compatible because their undivided upper bounds
can be added. The missing ingredient is a lower estimate of their
combined coverage against the actual appropriate $H_j\,d\mu_B$,
or a separate bound on the uncovered part. In particular none of
these one-link tests moves between index components inside the
positive collar.

## 8. Separation of the pointwise criteria

This example checks that the difference from rank counting can be
strict even for the untruncated scale in Q (A6). It is an example
of *rectangular spectral and perturbation data*. It makes no claim
that a link field realizes the data, or that an integral lower
bound holds.

At the fixed-side scales of §5 put $u=w_r$, $m=\lfloor V^{7/8}\rfloor$.
Then $m u^2\to\infty$ in both parities. Give each of $V$ sites a
fixed number of quaternionic lines, reserving a right line and
$1+h$ left lines at the origin for $S,T$. Use a square hard domain
and codomain with matching site coordinates. Take $Y=0$. In the
hard block take $m$ lines at each height $u^2,2u^2,4u^2,\ldots$
through the last height at most $1/2$, and unit heights on the
remaining lines. The number needed is $O(m\log V)=o(V)$.
Use mutually orthogonal Fourier vectors on an enumeration of the
sites outside a ball of radius $C\log V$ around the origin, on a
single available line per site, for these nonunit heights. They are
orthogonal also over the quaternions by taking the ordinary complex
subfield. Use the same bases left and right. A hard band below
one of fixed width ratio now has diagonal at most $C_L m/V$.

Use the same exponential distance weights $K_e$. Give one mark
incident to the origin the perturbation $Y_t=t v$ for a unit
quaternionic column $v$ in $T$, leaving $G$ fixed. Let all other
perturbations vanish. At this mark $a_e^2=2$, $b_e^2=2(1+h)$.
The two local inverse norms are bounded independently of $V$.
On the unit part this follows from the Hilbert–Schmidt norm of
$K_e$, and on the rest the bound is
$C\sqrt V u^{-2}\exp(-\kappa(C\log V-1))$ for sufficiently large
ball constant $C$. With the interior radius cost $1+\sqrt\beta$,
the first derivative test gives $q_e\asymp\beta^{-1/2}\gg u$.
Taking $\mathcal W=\{u\}$ gives $D_e=0$ for large $V$, since
$C_Lm/V\to0$ and $a_e^2$ is fixed. Thus $B_{0,1}(u)=2$.

In contrast the Q annular rank at $u$ is at least $m$ (take its
fixed widening factor at least two). In its prefix estimate (A6),
indices $i\le m$ have $v_i=u^2$, and indices $i>m$ cost at least
$m$ in the divisor. The corresponding pointwise score after division
by $u^2$ is at most $C(u^2+1/(m u^2))=o(1)$, also for the supremum
with Q (A7)'s decreasing weights $w_i\le1/i$. Even a fixed annular
test at any height $\theta\le q_e$ with the gain $\theta^2/u^2$
has this small bound, since either $\theta<u^2$ or at least $m$
spectator lines are in the widened annulus. The direct score at
$s=0$ vanishes. This separates the numerical hypotheses while leaving
the question of actual gauge coverage open.

## 9. Finite algebra checks

The following block is runnable with `python3 -I -B` and SymPy.
It checks both endpoint charges on 15,625 arrays, including ties,
and the triangular factorization, Hermitian dilation and left null
graph on real blocks with symbolic entries. The checks concern these
finite identities only. They do not sample the link integral.

```python
from fractions import Fraction as F
from itertools import product
from sympy import Matrix, diag, eye, symbols, zeros

count = 0
for x in product([F(0), F(1, 8), F(1, 4), F(1), F(3)], repeat=6):
    total = [sum(y for y in x if y >= v) for v in x]
    assert sum(v / (1 + t)**2 for v, t in zip(x, total)) <= 1
    for cap in (1, 2, 4):
        assert sum(v for v, t in zip(x, total) if t <= cap) <= cap
    count += 1
print("Endpoint arrays", count)

def dilation(A):
    n, k = A.shape
    return zeros(n, n).row_join(A).col_join(A.T.row_join(zeros(k, k)))

g, d, c, b, y, e, f = symbols("g d c b y e f", nonzero=True, real=True)
for h in (0, 1):
    Y = Matrix([y] + ([e] if h else []))
    B = Matrix([b] + ([f] if h else []))
    G, Gt, C = Matrix([[g]]), Matrix([[d]]), Matrix([[c]])
    L = eye(h + 2)
    L[:h+1, h+1:] = B * Gt.inv()
    L = L * diag(eye(h + 1), Gt * G.inv())
    R = eye(2)
    R[1, 0] = c / d
    E = diag(Y, G)
    M = L * E * R
    assert M[:h+1, :1] == Y + B * Gt.inv() * C
    assert M[:h+1, 1:] == B and M[h+1:, 1:] == Gt and M[h+1:, :1] == C
    if h:
        v = Matrix([-e, y])
        k = v.col_join(-Gt.T.inv() * B.T * v)
        assert (M.T * k).applyfunc(lambda x: x.expand()) == zeros(2, 1)
    X = diag(L, R.T)
    assert X * dilation(E) * X.T == dilation(M)
print("Passed both parity blocks")
```
