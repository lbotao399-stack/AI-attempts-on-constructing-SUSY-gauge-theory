# The lower integral at one shared end and at final closure

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **44e04c2ee99f8c798e454329263b8c7051470a5d**.

Use [the exterior estimates (1)–(7)](overlap_doubling_ends_dec22.md)
at **c3a6706f56594e4619b30a751d0ffb68061c1453**. Work at zero
mass on long intervals satisfying (6) there at level $l\ge1$,
with their inherited exterior tests. The $d$-layer observations
in $g$ still use mass $m$. Consider either of the following ratios
$K$ on two intervals in like orientation.

* With one common split variable join the two right ends or the
  two left ends. Use $K=J$ of [single join (2)](overlap_doubling_join_dec22.md)
  and $g_{\rm tot}=g$ at this end.
* With both split variables common close the two-interval circle.
  Use $K$ of single join (1) at $q=2$, and $g_{\rm tot}$ the sum
  on its two cuts.

For any probability on the tested intervals at these fixed common
variables, draw $X,Y$ independently from this same probability.
In the first case let $\mathcal E$ require $\log J\ge-C_2 lH$,
and in the second use the whole space. For sufficiently large
fixed $C_2$ we prove
$$
 \boxed{\displaystyle
      K e^{-g_{\rm tot}}\le e^{C l H_0},\qquad
      \mathbb E[\mathbf1_{\mathcal E} K e^{-g_{\rm tot}}]
                                  \ge e^{-C l H_1\ell}.}            \tag{1}
$$
For the uniformity of constants in applying this result to
[repeated joins](overlap_doubling_tree_dec22.md), use the first
bound of (6) of the exterior estimates with coefficient one,
and any fixed sufficient coefficient on the weighted bound.
The latter can also be taken one at large $N$ by tree §3.
The upper bound here follows from (7) there, using the four
intervals and taking the square root in the first case.

## 1. Two separate sample additions

Let $Z,R$ be the matrices in single join (2) or the two
averages in (1) there, so $K=|\det(R Z^{-1})|^{1/2}$. In the
first case write $B_i,C_i$ for the two end compressions of
$\widehat Z_i,\widehat R_i$, and $D_i=(C_i-B_i)/2$, $i=X,Y$.
In the second use the two full unitaries and $D_i=\Delta_i$.
Partition into the classes of
[regular inverse §2](overlap_common_inverse_dec22.md) at the
participating ends only. The number of marks is bounded by
$C l A L^3\beta^{-3/2}$ and the log number of classes by
$C l H_0$. Indeed one may encode the marked positions by a
binomial subset of $C A L$ positions and use $C\beta$ cells
per mark. If the mark bound exceeds the number of positions,
use all subsets and the latter number of cells per position.
Fix a common reference $*$ in each nonempty class.

At $(*,*)$ both $R_*,Z_*$ have bounded inverses, by single join
§2 or by unitarity. Write
$$
 Z=Z_*+B'_X+B'_Y,\qquad R=R_*+B'_X+B'_Y+U_X^0+U_Y^0 .
$$
For the one-end case $B'_X$ inserts $(B_X-B_*)/\sqrt2$ in
the upper right and $B'_Y$ inserts $-(B_Y-B_*)^\dagger/\sqrt2$
in the lower left. For $U_i^0$ insert $2(D_i-D_*)$ by the same
rules. For closure take $B'_i=(B_i-B_*)/2$, $U_i^0=D_i-D_*$.
Let $V_i$ replace each $D_i-D_*$ in $U_i^0$ by the first line
of exterior estimates (5), that is, by
$\beta^{-1/2}\mathcal D_*(a_i-a_*)$. Extend adjointed maps
from real variables by complex linearity. For closure take the
direct sum over both ends. Then
$$
 \begin{aligned}
 \|B'_i\|+\|V_i\|&\le C\beta^{-0.11},&
 \|V_i\|_{\rm HS}^2+\|U_i^0\|_{\rm HS}^2&\le C l H,\\
 \|U_i^0-V_i\|_{\rm HS}^2&\le C l H_0,&
 \|\Lambda U_i^0\|_1+\|\Lambda V_i\|_1&\le C l A\beta^{11}.
 \end{aligned}                                                       \tag{2}
$$
Use (4)–(6) of the exterior estimates, the operator bounds
of [coordinates (6)](overlap_common_coordinates_dec22.md) and
the uniform within-class difference $2\beta^{-1/8}$ on the first
$L$ layers. The far operator error has the exponentially decreasing
bound of coordinates §3. The approximation $V_i$ has output and
input through $P_J$. In closure the off-end errors of the actual
responses are included in (6) of the exterior estimates.

Define for each $i$
$$
 \begin{aligned}
 s_i&=B'_i Z_*^{-1},&
 C'_i&=s_i(1+s_i)^{-1}+B'_i(R_*^{-1}-Z_*^{-1}),&
 L_i&=V_i R_*^{-1},\\
 T_i&=C'_i+L_i,& K'_i&=T_i(1-T_i)^{-1},&
 U_i&=B'_i+U_i^0-K'_i R_*,\\
 R_0&=(1+K'_X+K'_Y)R_*,& M&=R_0^{-1}.
 \end{aligned}                                                       \tag{3}
$$
Thus $R=R_0+U_X+U_Y$. The norms of $T_i,C'_i,L_i$ are at most
$C\beta^{-0.11}$, and $M$ is uniformly bounded. We need
$$
 \begin{aligned}
 \|U_i\|_{\rm HS}^2&\le C l H_0,\qquad
             \|\Lambda U_i\|_1\le C l A\beta^{12},\\
 \|L_i\|_{\rm HS}^2&\le C l H,\qquad
             \|\Lambda L_i\|_1\le C l A\beta^{11}.                 \tag{4}
 \end{aligned}
$$

## 2. The background inverse and the coordinate lists

For the one-end case conjugate $Z_*$ by
$\operatorname{diag}(1,Q_{\rm H})$ from $E_+\oplus E_+$ to
$E_+\oplus E_-$. In these coordinates it is the restriction of
$$
     2^{-1/2}\begin{pmatrix}1&P'\\-P'&1\end{pmatrix},
$$
where $P'$ is the spatial end compression of $2P_*-1$ on the
full two-leg spectral space. This is a Hermitian **symbol**
in the off-diagonal positions for real angle. The displayed
matrix and its inverse are multiplication operators, with inverse
norm at most $\sqrt2$ by the Gram matrix on the full space.
Both preserve the indicated summand and its orthogonal complement.
The entries of the inverse have the same type of exponential
coefficient bound as the original after decreasing the exponent.
Indeed conjugate spatially by the exponential of distance to a
site times a small constant and move the angle into a small
complex strip. Both changes cost arbitrarily small operator norm
by the exponential row and column sums of
[crossing (3)](overlap_crossing_weight_dec20.md). Apply the inverse
identity, undo the conjugation for each matrix entry and shift
the Fourier contour. The same conjugation by the fixed diagonal
turns $B'_i$ into single-position multipliers. In closure $Z_*$
is already a unitary multiplier times $Q_{\rm H}$ and $s_i$
is a multiplier as in regular inverse §4. The diagonal operations
preserve every absolute frequency weight used here.

In particular $Z_*^{-1}$ and $B'_i$ have bounded norm after
conjugation by $\Lambda$, with that of $B'_i$ tending to zero.
The latter follows by splitting the coefficient sums at fixed
height and using the uniform near operator difference first.
Also $\|B'_i P_{2J}\|_{\rm HS}^2\le C l J A/\beta$ by exterior
estimates (4),(6). For $F_i=T_i-s_i(1+s_i)^{-1}$ use
$$
 F_i=-B'_i Z_*^{-1}(R_*-Z_*)R_*^{-1}+L_i,\qquad
 K'_i=s_i+(1-T_i)^{-1}F_i(1+s_i).
$$
The first line of (4) follows as follows. $F_i$ has finite rank,
weighted trace at most $C l A\beta^{11}$, and squared Hilbert–Schmidt
norm at most $C l H$. For the last assertion compress $R_*-Z_*$
through $J$ at trace error $C l H_0$ with bounded operator error,
using exterior estimates (4),(6). The tail
$(1-P_{2J})Z_*^{-1}P_J$ has norm at most $C e^{-cJ}$ by the
coefficient bound, and the remaining factor uses the estimate on
$B'_i P_{2J}$. Now $(s_i+F_i)R_*=B'_i+V_i$, so the correction
in $K'_i-s_i-F_i$ costs at most $C\beta^{-0.11}\sqrt{l H}$ in
Hilbert–Schmidt norm. For the weighted trace use
$$
 (1-T_i)^{-1}=(1+s_i)+(1+s_i)F_i(1-T_i)^{-1}
$$
on the left of $F_i$, and $s_i R_*-B'_i=s_i(R_*-Z_*)$.
Thus $U_i$ has finite rank and obeys (4). The $L_i$ estimates
follow directly from (2).

Use the two variable lists of regular inverse §4 on $C'_i,L_i$.
For $C'_i$ take multiplier coefficients separately for $B'_i$
and $s_i(1+s_i)^{-1}$ in the indicated fixed frames.
Their summed squares weighted by $(1+h_i)^{14}$ are at most
$C l A/\beta$. Indeed the first bound is exterior estimates (4),(6).
For the second one, the convolution estimate there in regular
inverse §4 applies with the new exponentially bounded inverse.
The weighted absolute row and column sums for $s_i$ with power
seven tend to zero by the within-class estimate and the exponential
tail, so its inverse expansion has uniformly bounded such sums.
Use the same coefficient radii $\beta^\kappa(1+h_i)^{-6}$ and
weights $\mu_i=2(1+h_i)$. For $L_i$ use the components of
$\beta^{-1/2}(a_i-a_*)$ at radius $\beta^{0.04}$ and weight two.
The summed squares before dividing by this radius are at most
$C l A L^2/\beta$ by the fourth-moment test. Consequently for
the resulting coordinates $t_i$ and $p=\lceil C_4\ell\rceil$,
$$
 \begin{aligned}
 \sup_i|\mu_i t_i|&\le1/2,\qquad
 \sum_{i\ {\rm variables}} (|\mu_i t_i|^2+\mu_i^{-p})
                          \le C l H_1,\\
 \|C'(t)\|&\le C\beta^\kappa,\qquad
 \|L(t)\|\le \beta^{0.05} .                                        \tag{5}
 \end{aligned}
$$
The first line is at real samples. The second holds on the
complex unit polydisc with holomorphic finite restrictions by
the summable radii and the map estimate of coordinates (6).
Take $C_4$ sufficiently large using the same height counts
as regular inverse (8).

## 3. The quadratic scalar in the one-end formula

Put $U'=U_X+U_Y$ and
$$
 Q=R^\dagger R-Z^\dagger Z,\quad Q_0=R_0^\dagger R_0-Z^\dagger Z,
 \quad F_0=\det(1+U'M)\exp[-\operatorname{Tr}(U'M)] .
$$
We prove for real $b$ on a class
$$
 \boxed{\displaystyle
 K=e^{g_{\rm tot}+b}|F_0|^{1/2},\qquad
 |b|\le C l H_1,\qquad |F_0(X,X)|\ge e^{-C l H_1}.}                 \tag{6}
$$
At closure use [regular inverse §3](overlap_common_inverse_dec22.md)
with $\widehat R_*^\dagger=R_*^{-1}$, (2)–(4), and the
direct-sum comparisons in exterior estimates (7). In detail
$\|Q\|_{\rm HS}^2\le C l H_0$ by the Gram identity there:
the two regular differences are small in operator norm and
each response error has squared Hilbert–Schmidt norm $C l H_0$.
The same bound holds for $Q_0$. The second-order error in the
first-order log expansion is thus $C l H_0$. The linear trace
restoration in regular inverse (7) and the trace comparisons
of exterior estimates (7) have this same cost. The diagonal
has $K=1$, $g_{\rm tot}=0$.

For a single end put $P=Z^\dagger Z-1$, $D=D_X-D_Y$,
$B=B_X-B_Y$. Then
$$
 \begin{aligned}
 P&=\tfrac12\begin{pmatrix}B_Y B_Y^\dagger-1&B\\
                    B^\dagger&B_X^\dagger B_X-1\end{pmatrix},\\
 Q&=\begin{pmatrix}0&D\\D^\dagger&0\end{pmatrix}+Q_{\rm diag},
                 \qquad \|Q_{\rm diag}\|_1\le C l H_0 .
 \end{aligned}                                                       \tag{7}
$$
Indeed each diagonal defect of a compressed unitary is a product
of its off-end blocks with their adjoints. The physical and
background off-end blocks differ by $O(l H_0)$ in trace norm by
exterior estimates (6), and the background blocks are exponentially
small in operator norm. In particular $\|P\|\le C\beta^{-0.11}$
within a class. We have
$$
 \|Q\|_{\rm HS}^2+\|Q_0\|_{\rm HS}^2\le C l H,\qquad
 \|Q-Q_0\|_{\rm HS}^2\le C l H_0,\qquad
 \|Q P\|_1\le C l H.
$$
The first two follow from (2),(4),(7) and
$Q-Q_0=R_0^\dagger U'+(U')^\dagger R_0+(U')^\dagger U'$.
For the last use the trace tail of $D$ through $J$, the
compressed Hilbert–Schmidt bound for $B$ of §2 and the exponentially
small diagonal of $P$ against $\|D\|_1\le C l A$.

Let $T_0=Z^{-\dagger}Q_0 Z^{-1}$. Since $R_0,Z$ and their inverses
are uniformly bounded, $1+T_0$ has spectrum in a fixed compact
positive interval. Also
$$
 \operatorname{Tr}|T_0|^3
                       \le C l(\beta^{-0.11} H+H_0).
$$
To see this, replace the off-diagonal $D$ in (7) by its two
linear terms from (2), each small in operator norm with squared
Hilbert–Schmidt norm $C l H$. The remainder in $Q_0$ has bounded
operator norm and squared Hilbert–Schmidt norm $C l H_0$.
Use the triangle inequality in the Schatten 3-norm, absorbing
the two bounded inverses. Thus Taylor's inequality gives
$$
 \tfrac12\log|\det(R_0 Z^{-1})|=
     \tfrac14\operatorname{Tr} Q_0(1+P)^{-1}
              -\tfrac18\operatorname{Tr} T_0^2+O(l H_1).
$$
Add $\operatorname{Re}\operatorname{Tr}(U'M)/2$ to restore
$Q$ in the first trace, with error $C l(H_0+\sqrt{H H_0})$
by $M-(1+P)^{-1}R_0^\dagger=-(1+P)^{-1}Q_0 M$.
In the second trace replace $Q_0$ by $Q$ at the same cost, then
$(1+P)^{-1}$ by identity at cost $C l\beta^{-0.11}H$. In the
first trace keep $1-P$, since the remaining cost is at most
$C\|Q P\|_1\|P\|$. Therefore the restored scalar is
$$
 \begin{aligned}
 \tfrac14\operatorname{Tr}(Q-QP)-\tfrac18\operatorname{Tr}Q^2
     &= -\tfrac14(\operatorname{Re}\operatorname{Tr} B^\dagger D
                                 +\|D\|_{\rm HS}^2)+O(l H_0)\\
     &=g(X,Y)+O(l H_0)
 \end{aligned}
$$
by (7) and the trace and symbol comparisons of exterior estimates
(6). This proves the factorization by
$RZ^{-1}=(1+U'M)R_0 Z^{-1}$. On the diagonal $Q$ has only
the trace-small diagonal blocks, and $R,Z$ have bounded inverses
by single join §2. Thus $|\log K(X,X)|\le C l H_0$ by the
positive Gram log bound and $g(X,X)=0$. This proves (6).

## 4. Residual integral and restriction

We detail the use of the [six-row estimate §§1–3](overlap_common_rows_dec22.md)
so that growth of the weights or a nonunitary reference cannot
enter the exponent unnoticed. Substitute (3) here for the real
sample matrices there, with $C'_i$ in place of $C_i$ and
$R_*^{-1}$ everywhere in place of $\widehat R_*^\dagger$.
The identities (2)–(4) there use only multiplication, in
particular
$$
 M=R_*^{-1}(1-T_j)(1-T_i T_j)^{-1}(1-T_i)
                  \qquad ((i,j)=(X,Y),(Y,X)).
$$
The inverse in the middle is bounded by two when the other sample
alone is continued on (5). With the same auxiliary scalar
$\beta^{3\kappa}$ each squared row bound of six-row (5) acquires
only the factor $C l$, hence is at most $C l H_1$.
The discrepancy of the two traces is bounded by
$C l\sqrt{H H_0}$. For the frequency weight take
$$
       \Lambda'=2(1+\beta^{-20}\Lambda^{1/2}),\qquad
         \operatorname{Tr}(\Lambda')^{-p}
                    \le C A\,2^{-p}\beta^{320}\le C H_1 .
$$
Indeed (4) bounds every weighted row trace on the other polydisc
by $C l A\beta^{16}$, since the products in those rows start
with $U_i$ or $L_i$, the inverse is bounded, and the remaining
factors cost at most $C\beta^2$. The row operator norm also
costs at most $C\beta^2$. Thus the additional squared norm from
the weight is at most $C\beta^{-40} l A\beta^{18}$ by the
weighted trace inequality there. The frequency count uses
$|j|/\beta^{320}$ in the integral test, increasing $C_4$.

Consequently the complementary-minor and Taylor coefficient
argument of six-row §3 applies with $l H_1$ throughout in place
of $H_1$. Specifically the two vector bounds are $e^{C l H_1}$,
the sum of $p$th powers of the weights is at most $e^{C l H_1}$,
and the trace norm lower bound of the normalized finite sample
matrix is $e^{-C l H_1}$ by (6) and the trace discrepancy.
Truncating weights at $e^{-C_5 l H_1}$ for large enough $C_5$
gives retained rank at most $e^{C(1+p)l H_1}$ and error below
half this trace norm lower bound. Cauchy–Schwarz, then independent
sampling as there, gives expectation at least $e^{-C l H_1\ell}$
for $K e^{-g_{\rm tot}}$ within a class. Keep only same-class
pairs, of total probability at least $e^{-C l H_0}$. Finally
in the one-end case the rejected pairs cost at most
$\exp[-(C_2-C)l H]$ by exterior estimates (4). Since
$H_1\ell=o(H)$, choose $C_2$ fixed large enough. This gives
(1) on the required support.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
