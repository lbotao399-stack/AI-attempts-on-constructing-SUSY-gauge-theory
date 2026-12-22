# Tests at individual ends and a bound on the full circle

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **44e04c2ee99f8c798e454329263b8c7051470a5d**.

Use [the single join (1)–(5)](overlap_doubling_join_dec22.md)
at **f5dfa7c98fc10b793175df39da1c8ea2296f436a**. Take
$N=32\cdot3^i$, $A=N^3$, $V=N^4$, $\beta/\log N$ in a compact
positive interval, and the original smooth gauge weight $d\mu_\beta$.
Write $Z_v=\int p_v\,d\mu_\beta$ and
$d\mathbb P_v=p_v\,d\mu_\beta/Z_v$ on that torus. Split the time
circle into $q$ intervals, of lengths $k=\lfloor N/q\rfloor$ or
$k+1$, with
$$
 \beta^{9/10}\le q\le\beta^3,\quad q\ {\rm even},\qquad
 m=e^{-t},\qquad t\ge C_0(k+1)(1+\log N).
$$
The lower comparison will use a power of two for $q$. On each
cut use a separate copy of the exact nonnegative
[split (2)](overlap_frequency_mixture_dec20.md) after the crossing
links are put to identity. Write $\xi$ for the auxiliaries of a
single cut. A sample of one interval includes its two auxiliaries,
has positive split support and finite slice costs. Use
$$
 \begin{aligned}
 \ell&=1+\log\beta,\qquad d=\lceil\beta^{3/4}\rceil,\quad
 \tau=(\ell^{33}\beta^{-3/2})^{1/4},\quad h=c\tau d,\quad
 \alpha=1/1000,\quad \kappa=\alpha/100,\\
 H&=A\ell^2/\beta,\qquad H_0=A\beta^{-1-\alpha/3},\qquad
 H_1=A\beta^{-1-\kappa},\qquad \Lambda(j)=(1+|j|)^{1/8}.
 \end{aligned}
$$
Here $c>0$ is sufficiently small. $H$ from now on is a size
bound. $P_J$ cuts absolute half-integer frequencies at
$J=\lceil C_1\ell\rceil$ for a sufficiently large fixed $C_1$.
All tests below admit a common integer level $l\ge1$ of bounded
expectation per interval under the lifted $\mathbb P_m$, with
constants independent of the number of cuts.

## 1. The test at a leaf

For a time interval $X$ write $W^{(d)}_{X,m}$ for the direct sum
of the two outer compressions from its two length-$d$ ends, and
$n_h(B)=\sum_{j\ {\rm singular\ slots}}\min(1,e^h\sigma_j(B))$.
At level $l$ impose
$$
 \begin{aligned}
 n_h(W_{X,v}-W^{(d)}_{X,m})&\le l A\tau^3,\qquad
       \|\Lambda W_{X,v}\|_1\le l A,\qquad v=0,m,\\
 0\le\log(p_{XX,m}/p_{XX,0})&\le l H_0 .                            \tag{1}
 \end{aligned}
$$
The subscript 1 denotes trace norm. For every power of two $b\ge2$
with $2b+2\le|X|$ split off the two $b$-slice ends, keeping the
middle. Denote the pieces by $I$. At zero mass impose also
$$
 L(X,b)+\sum_{I\ {\rm pieces}}\|W_{I,0}\|_1
                  \le l A(1+\log b)^2                              \tag{2}
$$
with the nonnegative loss of [frequency trim §1](overlap_frequency_trim_dec20.md).
All tests are imposed also after time reversal with the two
auxiliaries interchanged.

Here is the length dependence in (1). For each interval of length
$j\le k+1$ inequality
[mass increment (2)](overlap_length_increment_dec22.md) improves to
$$
 0\le\mathbb E_m\log(p_{II,\beta^{-16}}/p_{II,m})
                    \le C A(j\tau^4+\ell\beta^{16}).
$$
Partition time into $\lfloor N/j\rfloor$ copies up to a remainder,
removing one copy if the remainder is one. Split any long remainder
into pieces of length at least two. Apply the two surface inequalities
as in that proof to the entire sum, with $\mathbb E_m\|W_{I,m}\|_1
\le C A$ by [translated tests (2)](overlap_sewing_tests_dec20.md)
and $\|W_{I,\beta^{-16}}\|_1\le C A\beta^{16}$. Discard the remainder
by nonnegativity and use translation. Thus for $j$ between $k/4$
and $k+1$ the right side is at most $C A k\tau^4$.
In mass increment (3)–(6) for these lengths the middle still has
more than three times the auxiliary depth $\lceil u_0^{-16/7}\rceil$,
$u_0^2=\log\beta/\beta$, and all the translated tests used there
hold for every piece. There is no other use of the fraction of $N$.
Now in [prescribed half §§1–3](overlap_length_boundary_dec22.md)
use $|X|$ instead of $N/2$. There are at least $c' k$ lengths
in the average and at most $2d$ positive endpoint terms, each
bounded by $C A k\tau^4$. The last short-join comparison uses
distances at least $|X|/3-1$ at the outside. This gives
$\mathbb E_m n_{2h}(W_{X,m}-W^{(d)}_{X,m})\le C A\tau^3$.

For any $2\le j\le k+1$ use the pointwise tail
[mass comparison (2),(5)](overlap_frequency_mass_dec20.md).
With $x_i=\log^+(1/\sigma_i(b_{I,0}))$ and the fixed small
$\epsilon$ there, for large enough $C_0$,
$$
 \begin{aligned}
 \#\{x_i>\epsilon t/2\}&\le C j^2,\\
 \mathbb E_m\sum_{i\ {\rm slots}}(x_i-\epsilon t/2)_+
   &\le C j^2(j+\mathbb E_m S_I)\le C(k+1)^3(1+\log N)
                                             \le C A\beta^{-17/10}.
 \end{aligned}
$$
Here $S_I$ is the sum of positive inverse spatial gap logarithms
from translated tests (2). The same proof as mass comparison §2
bounds the expected doubled log ratio and weighted trace of
$W_{I,m}-W_{I,0}$ by $C H_0$. At frequency cutoff zero the
inverse split before (5) there gives rank $C j^2$ plus trace
error $C A e^{-c't}$, so the change also costs at most
$C A\tau^3$ in $n_h$. We used
$n_h(B)\le\operatorname{rank}B_1+e^h\|B-B_1\|_1$ and the singular
split of the other error at $e^{-2h}$. For (2), the zero-mass
log loss without its trace terms is at most the same log loss
at $m$ plus $\log(p_{XX,m}/p_{XX,0})$ by positivity on pieces.
Translated tests (3) and the last comparison thus give the
expected bound $C A$ before the factor $(1+\log b)^2$. Sum with
its reciprocal over the dyadic depths. This proves bounded
expected level for (1)–(2).

## 2. Tests depending on just one end

At each exterior end use the following single-end tests, with
the right sides multiplied by $l$.

* Take the squared outer distances from the split Gaussian variable
  times $\beta$, and exponentially weighted temporal face deficits
  times $\beta$ on the $d$ layers, with bound $A$ as in
  [translated tests §3](overlap_sewing_tests_dec20.md). Use the
  short-interval count, transmitted trace and compact minimum in
  the third bullet of [inverse coupling §1](overlap_length_sources_dec22.md).
* Use the compact minimum in [low momenta §4](overlap_common_end_dec22.md)
  with bound one. For the single outer compression of $W_{I,m}$,
  $|I|=d$, use the trace and squared Hilbert–Schmidt errors to
  its $\tau$ regularization there with bound $H_0$ each, and
  require trace norm of the compression at most $A$.
* Take [coordinates (1)](overlap_common_coordinates_dec22.md)
  and its single bump mark count on just this end. The link
  coordinates $a_j(e)$, their clipping $\widetilde a_j(e)$ and
  depths $L=\lceil\beta^{0.002}\rceil$, $R_0=\lceil\beta^{0.05}\rceil$
  have exactly the meanings there.

All are tests of bounded expected level by the cited proofs.
Indeed the trace and squared errors to the $\tau$ regularization
are estimated there already on each length-$d$ end before adding
the middle error. The one-end tests use only $d$ layers, the
crossing and the auxiliary at that crossing. Under the lifted law
these variables have the same distribution for any partition here:
the gauge changes at other endpoints are beyond this neighborhood,
and the independent conditional splits integrate to one. If the
side used for removing the crossing link changes, the new common
frame differs by a simultaneous site rotation on both ends.
The split measure is invariant under it, including the orthogonal
Gaussian change. All tests may use either side. Use the least
positive integer $l$ satisfying all requirements. In particular
$\mathbb E_m l\le C$ and reversal preserves the level.

For each end use $B^d_X,D^d_X$ for the outer compressions of
$\widehat Z,\Delta$ from those $d$ layers at $m$. At a shared
$\xi$ point both samples toward their common end in like orientation.
Define
$$
 g(X,Y)=-\tfrac14\left(\|D^d_X-D^d_Y\|_{\rm HS}^2+
     \operatorname{Re}\operatorname{Tr}
       [(B^d_X-B^d_Y)^\dagger(D^d_X-D^d_Y)]\right).                 \tag{3}
$$
This is intrinsic to the cut. To check reflection, in the coordinates
of the last paragraph of [single join §3](overlap_doubling_join_dec22.md)
identify the reflected boundary with the original one by spin and
end identification and leg exchange. This sends the new $P$ to
$1-P$, since the leg exchange negates the rotation in boundary
sign §1. It takes $E_+$ to $E_-$ and the new $W$ to
$-S^\dagger W^\dagger S$, where $S$ is the leg rotation with
spectral reflection. Indeed $b$ becomes $-b^\dagger$ and the second
row is $T S$. Compose this identification with $Q_{\rm H}$ to
return to $E_+$. Then $\widehat Z,\Delta$ become
$-\widehat Z^\dagger,-\Delta^\dagger$ by $S|_{E_\pm}=\pm\mathrm i$.
Thus (3) is unchanged if both frames are reversed, or if the arguments
are interchanged. Common gauge rotations also preserve (3).

For any two tested ends at levels $l_X,l_Y$ put $l'=l_X+l_Y$.
Use the coefficient heights $h_i$ of coordinates (2), counting
frequency plus spatial separation. The short estimates are
$$
 \begin{aligned}
 \|D_X^d-P_J D_X^d P_J\|_1&\le C l_X H_0,&
 \|D_X^d-D_Y^d\|_{\rm HS}^2&\le C l' H,\\
 \sum_{i\ {\rm symbol\ entries}}(1+h_i)^{14}
                |(P_X^d-P_Y^d)_i|^2&\le C l'A/\beta,&
 |g(X,Y)|&\le C l'H .                                               \tag{4}
 \end{aligned}
$$
Here $P_X^d$ is the compressed multiplication symbol. Use inverse
coupling §1 and low momenta (6) on these ends alone. In the
coefficient argument the two near layer sums are bounded by
$C l'A/\beta$ and the distant error is exponentially small in $d$.
In the regular comparison the squared error and squared transport
cost each acquire one factor $l'$ by the compact minima. The last
bound uses the first three as in coordinates §2.

With any third tested end $*$ at this $\xi$, of level $l_*$,
the real maps $\mathcal D_*,\mathcal Z_*$ and the form $Q_*$
of coordinates (5)–(8), now differentiated on one short end
and compressed to its outside, give
$$
 \begin{aligned}
 \|D_X^d-D_*^d-\beta^{-1/2}\mathcal D_*(a_X-a_*)\|_{\rm HS}^2
                  &\le C(l_X+l_*) H_0,\\
 |g(X,Y)-\beta^{-1}Q_*(\widetilde a_X-\widetilde a_Y)|
                  &\le C(l'+l_*)\sqrt{H H_0}.                      \tag{5}
 \end{aligned}
$$
Indeed the fourth-power input, mark numbers and squared errors
there are all linear in the level. Products of two square roots
cost at most their summed levels. The operator, Hilbert–Schmidt
and trace bounds of coordinates (6) on the maps are independent
of level. The background derivative uses the same gapped contour
on the short double. In coordinates (8) the 2-norm of the resulting
predictor acquires $\sqrt{l_Y+l_*}$ and its sup norm is unchanged
by clipping.

## 3. Moving the ends through a long interval

For a long interval $X$ retain the tests of its two exterior
ends. We will need only the following bounds at the working
mass, with common constants:
$$
 \begin{aligned}
 \|W_X-W^{(d)}_{X,m}\|_1&\le C l H_0,\qquad
              \|\Lambda W_X\|_1\le C l A\beta^{10},\\
 \widehat Z_X&= B^d_X\ {\rm on\ each\ end,\ in\ direct\ sum}
                            + O_{\rm op}(e^{-c'd}).                  \tag{6}
 \end{aligned}
$$
The last line denotes an operator norm error. After removing
$Q_{\rm H}$ the symbol error has coefficients bounded by
$C e^{-c'(d+h_i)}$, decreasing $c'$ if needed. Indeed use
[comparison of ends (5)](overlap_frequency_ends_dec20.md) on
the gapped angular strip of [crossing (3)](overlap_crossing_weight_dec20.md),
then combine the separate spatial and frequency bounds with
the distance bound by their geometric mean. Thus the weighted
coefficient sum for the error is at most $C A e^{-c'd}$.
In particular the first and second lines of (4) and the first
line of (5) transfer to actual compressions at this accuracy:
the trace error is $C l H_0$, hence also its squared
Hilbert–Schmidt cost by contractivity. The weighted trace holds
also on the other side by normality of $W$ and commutation of
the frequency weight with the fixed rotations and signs.

Consider a circle as in single join (1) whose intervals all
satisfy (6) and whose adjacent ends have the common splits.
Use $F$ of that formula. Then
$$
 \boxed{\begin{aligned}
 \|F^\dagger F-1\|_1&\le C H\sum_{X\ {\rm intervals}}l_X,\\
 \log|\det F|^{1/2}
       &\le \sum_{\rm cuts} g(X,Y)+ C H_0\sum_{X\ {\rm intervals}}l_X .
 \end{aligned}}                                                      \tag{7}
$$
Here the sum on cuts uses both sides of each actual crossing once.
For the four intervals of single join (2), no auxiliary is needed
on a matched exterior mirror, since its link differences are zero.

To prove (7) write $Z=M_{\widehat Z}$, $R=M_{\widehat R}$,
$U=\Delta_o-\mathcal S^\dagger\Delta_e\mathcal S$ and
$D_1=\widehat Z_o-\mathcal S^\dagger\widehat Z_e\mathcal S$. Then
$$
 Q=R^\dagger R-Z^\dagger Z
       =-U^\dagger U-(D_1^\dagger U+U^\dagger D_1)/2,\qquad
 Z^\dagger Z=1-D_1^\dagger D_1/4 .
$$
Replacing $U$ by the direct sum of the short differences costs
$C H_0\sum l_X$ in trace norm by (6), since all the factors
have bounded operator norm. Replacing $D_1$ by the corresponding
short differences costs $C A e^{-c'd}\sum l_X$ in the products,
using the tested trace norms of the short responses. The resulting
$Q$ is a direct sum and its trace is $4\sum g$. Its trace norm
is bounded by $C H\sum l_X$ by (4) and frequency compression
as in [regular inverse §1](overlap_common_inverse_dec22.md).
This gives the first statement since $F^\dagger F-1=Z^{-\dagger}QZ^{-1}$.
For the trace of this expression one may replace $(Z^\dagger Z)^{-1}$
by the inverse for the direct sum of short background averages
at cost $C H e^{-c'd}\sum l_X$. These averages have bounded
inverse by (6) and (1) of the single join, using Neumann inversion
of the perturbed global average. They need not be unitary averages
on isolated ends. The identity for $Z^\dagger Z$ persists up to
operator error $C e^{-c'd}$ for the direct sum. At each cut the
compressed fourth norm of the short $D_1$ obeys
$$
 \|D_1 P_{2J}\|_4^4\le C(l_X+l_Y) A(J L^3/\beta^2+\beta^{-10})
$$
by coordinates (1) and regular inverse §1. Hence (2) of that
proof bounds the trace replacement of the inverse Gram by identity
by $C(l_X+l_Y)H_0$ per cut. Equivalently use the positive
$(1-D_1^\dagger D_1/4)^{-1}-1$ for the short direct sum here,
absorbing the exponentially small error. This proves the second
statement by $\log(1+x)\le x$, including singular numerators.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
