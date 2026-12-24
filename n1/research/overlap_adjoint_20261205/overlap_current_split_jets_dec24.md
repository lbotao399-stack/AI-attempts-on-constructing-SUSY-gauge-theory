# Bounds at the physical powers after Taylor subtraction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2 and E13.2. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use the first multiplier of [filter (1)–(4)](overlap_current_split_filter_dec24.md)
at **3fdaa84b5f420aa0a477c939981cd9327682e73e**.
We take $\tau=a^{1/5}\beta^{-1/3}$, $0\le m\le1$,
$M=\Gamma D_m$ and all the stated thermal periods.
Use the original $a^{-3/2}v_i^T\lambda$ on a current
and $a^{1/2}v_j^T\lambda$ on the fine part of an
ordinary tag. Take compact physical current tests in a
common lift with fixed margins as before. Ordinary tags
can be any in [the joint series §1](overlap_joint_series_dec24.md)
on their original unit balls. On every fixed bounded
physical enlargement of the current support one has
$\|v_j\|_2\le C\sqrt\beta$. Indeed a sum over retained
widths has this bound globally by Cauchy–Schwarz on
the at most $C\beta$ widths through $1/a$ and on the
tail with weights $ah$ since the sum of $1/(ah)$ there
is bounded. The same global bound holds for the local
clover, polar and ray tags. For the additional fine tags
of [roots §1](overlap_joint_roots_dec24.md) without noise,
use the square sum through $1/a$. The remaining widths
give a pointwise bound $\sum_{n>1/a\ {\rm ternary}}n^{-2}
\le C a^2$ since one cell at each width meets a site.
This part has bounded norm on a fixed physical box.
One cannot use the same deterministic two-norm globally
for these tags. At identity take all cells, $l$ widths,
unit data aligned in a common lift and
$w_{n,X}=n^2/(N^2\sqrt l)$. The weight square sum is one
but the column norm is $\sqrt l$.

## 1. Local prescription on a pair

In $Q(P)$ of filter §3, $P$ the polynomial matrix of
filter (3), write $X=ax,Y=ay$ on the two endpoints.
For a current at $x$ and an ordinary tag at $y$ replace
the current test $f(X)$ by
$$
          \sum_{\substack{0\le j\le1\\{\rm Taylor\ orders}}}
             \frac1{j!}\left.\frac{d^j}{dt^j}
                    f(Y+t(X-Y))\right|_{t=0}.                      \tag{1}
$$
Use the reversed rule if the current is second. On two
currents average the two choices of expanding one test
about the other endpoint, in each case taking the sum
through order three. Do this componentwise before the
fine sums. In a joint test the other variables stay fixed.
For a retained ordinary tag $y$ is always the fine endpoint
of its actual row map. There is no Taylor replacement
of a transport, a clover or an ordinary profile. Denote
the resulting quadratic by $J(P)$. This defines a bilinear
skew rule on local fine sources before testing by any
ordinary column. Its dependence on the two current
positions of a joint test is only through their diagonal
derivatives. Its physical gauge and endpoint range,
apart from the input columns themselves, is $C a^{1/2}$.
Use zero extension in the lift. If the Taylor data or
original data are nonzero, both endpoints of the polynomial
are inside a fixed enlargement of the current support.

Define $E=Q(K)-J(P)$ in left-source order. For each
corresponding upper entry and fixed $1\le r<\infty$,
$$
 \boxed{\begin{aligned}
 \|E_{ij}\|_{L^r(\mathbb P_m)}
          &\le C_r\ell^C\beta^{-1/3}
                         &&\text{two currents},\\
 |E_{ij}| &\le C a^{2/5}\beta^2
                         &&\text{current and ordinary}.
 \end{aligned}}                                                     \tag{2}
$$
The first line takes unit $C^{12}$ current profiles.
The second holds deterministically with the same profiles.
The two-current error everywhere is at most $C\beta^{8/3}$.
Neither estimate uses the factor $a^3$ of the pole calculation.
No change is made on an equation tag.

## 2. Powers of the endpoint difference in operator norm

Take any list of real bounded diagonal site functions
$X_i$ equal to the desired physical coordinates in the
enlarged lift with differences bounded by $Ca$ on the torus.
Such functions are given by multiplying coordinates by a
smooth physical cutoff. Write $\delta_i B=X_i B-BX_i$.
For an ordered list of $j$ commutators write $\delta^j$,
using operator norm throughout this section. Exponential
Wilson locality in [local bands §1](overlap_folded_bands_dec24.md)
gives $\|\delta^j M\|\le C_j a^j$ for all fixed $j$ by
the absolute row and column sums with $j$ powers of distance.
At $k(x)=(1-\chi(x/\tau))/x$, continued by zero, one has
$$
 \begin{aligned}
 \|\delta^j k(M)\| &\le C_j a^j\tau^{-1-j},\\
 \|M\delta^j k(M)\|+\|(\delta^j k(M))M\|
                 &\le C_j a^j\tau^{-j},\\
 \|M(\delta^j k(M))M\|&\le C_j a^j \tau^{1-j}\qquad(j\ge1).
 \end{aligned}                                                       \tag{3}
$$
For the first line decompose on the spectrum by telescoping
$\chi(x/(2d))-\chi(x/d)$ at $d=\tau,2\tau,\ldots$
ending with $2d\ge2$. Each summand after division by $x$
is $d^{-1}$ times a fixed smooth compact function at $x/d$.
For such a function use Fourier inversion and the exponential
$e^{\mathrm i u M/d}$. One commutator inserts
$\mathrm i(u/d)\delta_i M$ integrated between two unitary
factors on the unit interval. Iteration gives terms with
$l$ insertions, $1\le l\le j$, total number of commutators
on the inserted matrices $j$, and norm at most
$C_j a^j |u/d|^l$. Integrate the rapid Fourier decay,
using $d\le2$, and sum the geometric bounds. At $j=0$
the scalar estimate suffices.

For the second line commute the product
$M k(M)=k(M)M=1-\chi(M/\tau)$. The same Fourier
calculation costs $C_j a^j\tau^{-j}$ and each term
with a commutator on $M$ costs at most this by the first
line. For the last line start with
$M k(M)M=M-M\chi(M/\tau)$. A positive number of
commutators costs at most $C_j a^j(1+\tau^{1-j})$
by the smooth compact function $x\chi(x)$ at scale
$\tau$. In the product rule with one end differentiated
use the second line, with both ends differentiated the
first. This proves (3).

Put $t_*=\beta^{-1/2}$ and for a column $v$ let
$$
        B(v)=\|\Pi_{t_*}v\|_2+(\tau/t_*)\|v\|_2 .
$$
Resolve each end at $\Pi_{t_*}$ in the Hermitian pairing.
On the complement insert $M^{-1}$ restricted to that
complement, costing at most $1/t_*$. It commutes with
the projection, including at mass zero. For $j\ge1$
this proves
$$
       |(v,\delta^j k(M) w)|
            \le C_j a^j\tau^{-1-j} B(v)B(w).                        \tag{4}
$$
The two-column bound without $B$ and with ordinary
counting norms instead follows from the first line
of (3). To pass from $k(M)$ to $K$ just apply the fixed
spin action $\Gamma C^{-1}$ to the input. The left
column in a transpose pairing is conjugated for (4).
All changed current columns still have the real clover
tensor and a deterministic spin profile.

## 3. Contracting the remainder

First, for either multiplier in filter (2), the error
in filter (3) is at most $C_B a^B$ for every fixed $B$
also in absolute row and column sums. Inside the path
range use the operator error times the ball count $C a^{-4}$.
Outside, $P$ vanishes. Multiply $k$ by a fixed smooth
cutoff equal to one on $[-1,1]$ supported in $[-2,2]$.
Its derivatives through order twelve are bounded by
$C a^{-D}$ for some fixed $D$ by the formulas of filter
§§1–2, using the entire integral near zero for the second
multiplier. Hence the absolute Fourier integral weighted by
$(1+|u|)^{10}$ costs at most $C a^{-D}$. In the argument
of (3) take the single function $\operatorname{dist}(x,\cdot)$
at a given output $x$, with unit differences instead of
$C a$. Its size never enters the commutator estimates.
Ten commutators give
$|K(x,y)|\le C a^{-D}\operatorname{dist}(x,y)^{-10}$.
Taking the geometric mean with the operator error from
filter (3) gives arbitrary powers of $a$ times the summable
fifth inverse power of the distance. This proves the assertion.

Work first with the polynomial $P$ in both the unsubtracted
and Taylor terms. Its difference from $K$ in the unsubtracted
term is negligible to every power. Use filter (3) on the
globally bounded columns and the row sum just proved on the
additional long-width tail. The latter costs $C a^2$ per site
before the operator, and the current is supported on at most
$C a^{-4}$ sites. The Taylor comparison itself needs only
the bounded physical enlargement.
For a current profile expanded from $Y$, use the integral
Taylor remainder of order $j=4$ or $2$. Each term has
$j$ factors of $X-Y$ and one derivative of order $j$
at $Y+t(X-Y)$ with $0\le t\le1$, integrated against
a fixed bounded weight. Insert on **both** ends a smooth
site cutoff equal to one throughout the needed enlargement
and compactly supported in a larger lift with margin.
This changes no contribution, by the path range and the
original difference before writing the integral remainder.
Extend $f$ periodically on a larger fixed coordinate box
covering the convex hull of this lift without any other
periodic copy. Its Fourier coefficients satisfy
$|\widehat f(k')|\le C(1+|k'|)^{-12}$ for the unit ball,
by integrating by parts. At each frequency the remainder
is a sum of products of

* $j$ endpoint differences, giving exactly $\delta^j P$
  on the enlarged lift,
* a factor bounded by $C(1+|k'|)^j|\widehat f(k')|$ and
  two separate phases evaluated at the two endpoints.

For each such term replace $\delta^j P$ by $\delta^j K$
at cost $C_B a^B$ in operator norm, using boundedness
of the chosen $X_i$. After summing, all these errors
remain negligible even with the physical row powers.
This method avoids estimating a sum of absolute inverse
entries over the growing kernel range.

For the two-current estimate, each end after removing the
physical multiplier $a^{-3/2}$ now has a clover column
with compact $C^1$ profile bounded by $C(1+|k'|)$,
including the cutoff and any remaining test. By the
[projection (1)](overlap_current_flow_projection_dec24.md)
and $\|v\|_2\le C\sqrt\beta$ on the unit ball,
$$
           \|B(v)\|_{L^{2r}(\mathbb P_m)}
               \le C_r\ell^C\beta^{-1}(1+|k'|).
$$
Apply (4) with $j=4$, Hölder and Fourier summation.
The series of $(1+|k'|)^{-12+4+2}$ in four dimensions
converges. The total cost is
$$
           C_r\ell^C a^{-3} a^4\tau^{-5}\beta^{-2}
                         = C_r\ell^C\beta^{-1/3}.
$$
For deterministic estimates use the first bound of (3)
and two norms $C\sqrt\beta$ with no cost for the phases.
This gives respectively
$$
       C a\tau^{-5}\beta=C\beta^{8/3},\qquad
       C a^{-1}a^2\tau^{-3}\beta=C a^{2/5}\beta^2 .
$$
This proves (2). The two pieces of the symmetrization
obey identical bounds after interchanging the endpoints
and using skewness. In particular the subtraction in
(1) is at the location of the other field, including
when the ordinary profile has no derivative bound.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
