# Conditional information with no lower bound on the sea mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14 and C18 at D01, D04 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [boxes (1)–(5)](overlap_massless_boxes_dec23.md) with
$N>a^{-12}$. Smaller tori already have $\log N\le C\beta$.
Write $L=\lceil\beta\ell^2\rceil$. For two nonempty arrays
$X,Y$ of links at axial separation $d$ measured between
endpoints, let $W$ consist of every other link. Use any
one of the four axes and
$$
               L/4\le d\le 2a^{-2}.
$$
Choose the mass for comparison only as $v=\max(m,e^{-t})$,
$t=a^{-3}$. Set
$$
 \begin{aligned}
 h&=C[A+V(1+\log t)/t],\quad T=\beta^6,\quad
 D_*=A+V(1+\log T)/T,\quad r=\lceil C_1\ell/\omega\rceil,\\
 K&=\lceil C_2 Vs\ell\rceil,\qquad
 K'=\begin{cases}
 K&d<\beta^{12},\\
 \lceil C_2D_*\rceil&d\ge\beta^{12}.
 \end{cases}
 \end{aligned}                                                       \tag{1}
$$
The constants are sufficiently large and independent of
the ambient period. For conditional mutual information
averaged under the **original** probability the estimate is
$$
 \boxed{\displaystyle
 I_m(X:Y\mid W)\le
    h+C\left[V e^{-c\omega d}+\log V+
                   \frac r d(\ell K+\beta K')\right].}             \tag{2}
$$
In particular $h/V\le Ca^3(1+\log(1/a))$. Multiplication
by all tested distances together on a dyadic list still
gives a vanishing per-site cost. The proof uses neither
a small total sign error nor $V e^{-\beta^6}<1$.

## 1. The determinant compared at its finite truncation

Use $M=\Gamma D_v$ in [filter (3)–(7)](overlap_spatial_filter_dec22.md),
blob **fab514213ca0ba8c9ecff284d84b747e0d55108b**. Take
$k=\lfloor d/200\rfloor$ and the same column assemblies
$Q_c,J_c,F_c$, with $M_0$ the sign truncation after $k$
terms. The bounds there follow from the Wilson gap, uniform
ball counts and $\omega d/\ell\to\infty$. Changing to $v$
only changes the coefficient of the sign to $(1-v)/2$
and the diagonal to $(1+v)\Gamma/2$. At fixed $W$ the
pure conditionals of $X,Y$ are independent, since no face
meets both. On their product support use the filter's three
restrictions $\mathcal G$ on the separate diagonal trace
sums of $F_c$. By boxes (4) at $v$ and filter (5),(7),
$$
 \begin{aligned}
 \mathbb P_v(\mathcal G^c)&\le e^{-cV\beta^{-2}s},\qquad
   \|M_0Q_c-1\|_1\le CVs\quad\text{on }\mathcal G,\\
 \|Q_c^{-1}\|&\le3,\qquad
  \left|\log|\det Q_c|-\operatorname{Tr}J_c\right|
                                  \le C V e^{-c\omega d}.
 \end{aligned}
$$
Here $\|\cdot\|_1$ is trace norm. In fact each of the
three nonnegative traces is bounded by the total. The
restriction and the weight $\exp(-\operatorname{Tr}J_c/2)$
both factor at fixed $W$.

In [expansion (1)–(3)](overlap_spatial_expansion_dec22.md),
blob **c8f87d9d6ac55c140a69ce9b9986348e2a412ed9**, now take
$J=\lceil t^2\rceil$ auxiliary copies, independent of $N$.
The triangular elimination gives the same
$F(1,1)=\det(M_J Q_c)$ with $\|M_J-M\|\le Ce^{-ckJ}$.
Every singular value of $M$ is at least $e^{-t}$. Thus the
log cost per slot is at most $Ce^{-ckJ+t}\le Ce^{-c'\omega d}$.
With $E_d=C V e^{-c\omega d}$, increasing $C$ or decreasing
$c$ throughout, put
$$
 g_0=\mathbf1_{\mathcal G}e^{-\operatorname{Tr}J_c/2}
                                   |F(1,1)|^{1/2}.
$$
Then on $\mathcal G$,
$$
                         e^{-E_d}p_v\le g_0\le e^{E_d}p_v.           \tag{3}
$$
This relative comparison avoids paying $Z_{\rm g}/Z_v$
on the sign approximation.

## 2. Two degree costs per volume

Take precisely the weights of expansion (2), short entries
$z^{1+\delta}$ at bin difference $\delta\le\lceil\beta^8\rceil$,
long ones $w^{1+\delta}$ and auxiliary entries $w^k$.
Let $F_*$ be the sum of the coefficients through degrees
$K,K'$ respectively in $z,w$. Define
$$
 g_*=\mathbf1_{\mathcal G}e^{-\operatorname{Tr}J_c/2}|F_*|^{1/2}.
$$
For sufficiently large $C_2$,
$$
                 \mathbb E_{\rm g}|g_*-g_0|
                              \le e^{-cD_*}Z_v/Z_{\rm g}.           \tag{4}
$$

Indeed on the two circles $|z|=|w|=e^\gamma$, with $\gamma>0$
fixed small, expansion (3) gives $|F|\le e^{CVs}$ on
$\mathcal G$. The auxiliary off-diagonal shift bound is in
operator norm, its return series geometric uniformly in $J$.
The physical part uses the signed bin masks and absolute
row and column bounds beyond $r$ of that proof. At each
slot $x$ of $M$, the ratio of
$\sqrt{x^2+\omega^2 f(x)^2}$ to $\max(|x|,\beta^{-1})$
has log at most $C\ell f(x)$ by expansion §3. Therefore
on $\mathcal G$ the weight is at most
$e^{CVs\ell}p_{\max(v,\beta^{-1})}$ by the circle identity
and filter (5). By boxes (4), the cost relative to
$Z_v/Z_{\rm g}$ is at most $e^{CVs\ell}$ on integration,
enlarging the constant. For the tail in $z$ among retained
$w$ coefficients, Cauchy and
$\big||u|^{1/2}-|u'|^{1/2}\big|\le|u-u'|^{1/2}$ now give
$C e^{CVs\ell-\gamma K/2}$. The same estimate applies to
the $w$ tail at $z=1$ if $d<\beta^{12}$.

At greater distances take the $w$ tail at $z=1$ **first**.
After elimination and right multiplication by $Q_c^{-1}$
the physical matrix differs from $M$ by at most
$Ce^{-ck}+C\omega^{-C}e^{-c\omega r\beta^8}\le e^{-3T}$
as in expansion (4). For $u=\max(v,e^{-T})$, each resulting
singular value is bounded by
$\sigma_j(D_v)+e^{-3T}\le(1+e^{-2T})\sigma_j(D_u)$
in increasing order. In particular
$$
  |F(1,w)|^{1/2}\le
          e^{6V e^{-2T}}|\det Q_c|^{1/2}p_u .
$$
Use filter (5) to cancel the weight up to $e^{E_d}$.
By boxes (2) at $T$ and Cauchy the integrated price of the
tail in units $Z_v/Z_{\rm g}$ is at most
$$
     C\exp[-\gamma K'/2+C D_*+6V e^{-2T}+E_d]\le e^{-cK'} .
$$
Both extra volume terms are $o(D_*)$ uniformly. Since
$D_*=o(Vs)$ this proves (4). The modulus is taken after
summing all retained coefficients.

## 3. Rank without a logarithm of the ambient period per slot

Fix $W$ again. Use [the first good cut §§1–2](overlap_spatial_separation_dec22.md),
blob **f602a64523044c3211d3535c1275aff49fde79a9**.
The site ranges $3k$ and link radii $4k$ are unchanged
by $J$. Across the chosen cut the endpoint sets of the
short and remaining crossings have respective sizes bounded
by $16rK/d,16rK'/d$. For each of the four assignment blocks
record its two degrees. The crossing type at each left
endpoint determines its contribution at all earlier cuts,
so first-cut selection constrains only the left internal
sum after fixing these records. The row and column reorderings
give one fixed sign, and the permutations inside each
crossing block are summed with their own signs. Consequently
one record contributes at most one product.

For the short choices the slot universe near the cut has
size at most $C(V/d)r(1+\beta^8)$ by separation (4), giving
log price $C(1+rK/d)\ell$. For the remaining choices use
the full universe of size $U=12V(1+J)$, but count **subsets**.
With $j'=\lceil16rK'/d\rceil$ the price per set is at most
$$
 \begin{aligned}
 \log\sum_{\substack{0\le l\le\min(U,j')\\{\rm subset\ sizes}}}
       \binom Ul
 &\le j'\log(e(1+U/j')),\\
 U/j'&\le C(1+J)d V/(rK')\le C(1+a^{-6})a^{-2}\beta^6 .
 \end{aligned}
$$
The first bound follows by weighting each term by
$(j'/(U+j'))^{l-j'}\ge1$ and using the binomial theorem.
Thus this price is at most $C(1+rK'/d)\beta$. The cut and
degree counters cost $C\log V$ once, absorbing the additive
$\ell+\beta$ as well. The separation rank $R$ of $F_*$
satisfies
$$
               \log(2+R)\le C\left[\log V+
                           (r/d)(\ell K+\beta K')\right].            \tag{5}
$$

## 4. Back to the original sea

Use $g=g_*+e^{-V^2}$ and $dQ=g\,d\mathbb P_{\rm g}/\mathbb E_{\rm g}g$.
By boxes (4), (3) and (4) above,
$\mathbb E_{\rm g}g\le3e^{E_d}Z_v/Z_{\rm g}$.
On $\mathcal G$ the event $g<e^{-E_d}p_v/2$ costs at most
$2e^{E_d-cD_*}$ in $\mathbb P_v$ by (4). Together with
$\mathcal G^c$ its cost in $\mathbb P_m$ is at most
$$
 e^h(e^{-cV\beta^{-2}s}+2e^{E_d-cD_*})\le C e^{-c'D_*},
$$
since $h+E_d=o(D_*)$ and $D_*=o(V\beta^{-2}s)$.
Off that event $\log(d\mathbb P_m/dQ)\le h+2E_d+\log6$.
Everywhere on the support use $p_m\le1$ and the added
constant to obtain $h+V^2+E_d+\log3$. Hence
$D_{\rm KL}(\mathbb P_m\Vert Q)\le h+2E_d+C$.

Conditioned on $W$, the first summand of $g$ is an
absolute square root of a kernel of rank at most $R$ because
the other factors separate. Apply [the product bound (2)](overlap_spatial_information_dec22.md),
blob **1a2c0a7e12811a90cb1242599fe0381d7816658d**, at each
conditioning value. The average conditional divergence
is at most the full one by the chain rule. Adding
$\log(1+\sqrt2 R)$ and using (5) proves (2).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
