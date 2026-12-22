# A smaller common loss in the one-Majorana thermal integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **f1d2229aea608c31401b9824261b5773cb3241a9**.

Use [transmitted volume (1)–(7)](overlap_transmitted_volume_dec22.md)
and [fourth powers (1)–(7)](overlap_volume_frames_dec22.md)
at **e6a0d959bcaab9ef82cb34030d0ef55070dda1c5**. In particular
$N=32\cdot3^i$, $A=N^3$, $V=N^4$, $\beta/\log N$ stays in a
fixed compact positive interval, $u_0=\sqrt{\log\beta/\beta}$,
$\tau=u_0^{4/7}$ and $d=\lceil\tau^{-4}\rceil$. The vacuum
uses the original smooth gauge law $d\mu_\beta$, periodic gauge
links and spatial spin, antiperiodic time and the full adjoint
overlap $D_m=m+(1-m)D$ at $0\le m\le1$ with one positive
Majorana weight $p_m=|\det D_m|^{1/2}$. Keep $Z_m=\int p_m d\mu_\beta$
and its probability $\mathbb P_m$.

## 1. Tests at a time diameter

Use the half notation of [translated tests §§2–4](overlap_sewing_tests_dec20.md)
**2aec064b53d718c7a40178e890027183c4c04fdc**. Here $H$ denotes
the size of the error in that test, $T$ its logarithmic factor:
$$
 H=A\tau^3,\qquad T=1+\log(A/H),\qquad
 a=H T=A(\log\beta/\beta)^{6/7}
                         [1+(6/7)\log(\beta/\log\beta)] .           \tag{1}
$$
At a pair of opposite link cuts use the same two copies of
the split gauge weight with common auxiliary variable $\xi$.
For a half $X$ of length $N/2$ use end pieces $I$ of length
$d$ and the middle. Define $L_X\ge1$ by the least level $L$
passing all tests of translated tests §3 with the following
changes. The first two bullets use the present $d$, unaltered
thresholds $L A$ and both outer ends. For the last bullet:

* At each end require $J_I\le L A$ of transmitted volume §2
  and the count of $|\lambda(\mathcal B)|\le u_0$ at most $L H$.
* Require the rank plus trace cost of transmitted volume (7)
  and the minimum of fourth powers §3 each at most $L H$.

Use infinite cost on the same null set as in translated tests.
The weight on outer squared row errors inside the new minimum
is $\tau^3/u_0^2$. For a probability $\rho$ on the physical
links write $D_\rho=D(\rho\mid\mathbb P_m)$ for its relative
entropy. Sample the auxiliary variables conditionally given
those links by the original split. For the two halves $X,Y$
at each starting slice $y$,
$$
 \frac1N\sum_{y\ {\rm time\ slices}}\mathbb E_{\rho,\xi}(L_X+L_Y)
                                      \le C(1+D_\rho/A).            \tag{2}
$$
For $D_\rho\le A$ first average the input over translations
and time reflection. This preserves the bound on entropy.
The unchanged depth, auxiliary Gaussian, weighted trace and
join estimates of translated tests (2)–(4) are uniform in
interval length and depth. The new estimates follow from
transmitted volume §§3–4, including $d u_0^4\le2\tau^3$,
and fourth powers §3. Each test is intrinsic to the half on the
split fiber. The sum of the two half levels is unchanged by
reversing the diameter and exchanging its two sides. For the
Gaussian terms the common change of endpoint frames is orthogonal
on the quaternions. Averaging the original offsets therefore
gives (2) without a symmetry assumption, as in translated tests §4.
For $A<D_\rho<\infty$, mix $\rho$ with $\mathbb P_m$ with weight
$A/D_\rho$ on $\rho$. Convexity gives entropy at most $A$ and
nonnegativity of all tests gives (2).

## 2. Recovering the whole response

Fix $L_X\le L$. Write $\mathcal W$ for the direct sum of
the three piece responses $W_{I,m}$, including the middle.
Let $U$ select the two outer ends and $P_{\rm in}$ select the
interior ends. Use the exact decomposition of
[two ends §3](overlap_terminal_ends_dec20.md)
**602a60a8066fe961f4fb0657d1f12b58acdb609c**:
$$
 \begin{aligned}
 G&=1+L_1\mathcal W,\qquad L_1=P_{\rm in}L_1P_{\rm in},\\
 W_{X,m}&=R\mathcal W R^\dagger-
       R\mathcal W P_{\rm in} L_1\mathcal W G^{-1}R^\dagger,\qquad
 \|L_1\|+\|R\|\le C,\quad \|R-U\|\le C e^{-c d}.
 \end{aligned}
$$
The sum of the piece trace norms and the join loss $L(X,d)$
of [frequency trim (1)–(3)](overlap_frequency_trim_dec20.md)
are bounded by $L A$. In particular $G^{-1}$ has norm at most
$e^{c_1/(2\tau^3)}$ outside rank $2\tau^3 L A/c_1$.
By transmitted volume (2) and its deterministic test,
$U\mathcal W P_{\rm in}$ has norm at most $e^{-c_1/\tau^3}$
outside rank $C L H$ for some fixed $c_1>0$. We can decrease
$c_1$ to include the term $(R-U)\mathcal W P_{\rm in}$
since $d\ge\tau^{-4}$. The retained product in the subtracted
term costs $C L A e^{-c_1/(2\tau^3)}$ in trace norm. The
discarded part has rank at most the sum of the two ranks,
expanding first on the left. In the first term changing $R$
to $U$ costs $C L A e^{-c d}$. Both full responses are
contractions. Interlacing with these retained estimates gives
$$
                        \|W_{X,m}-U\mathcal W U^\dagger\|_1
                                                 \le C L H .        \tag{3}
$$

Now take $L_X,L_Y\le L$ on the same fiber. With the same
half-integer frequency projection $P_J$, Fourier weight
$\Lambda(v)=(1+|v|)^{1/8}$ and multiplication symbols
$P_X(\theta),P_Y(\theta)$ as in translated tests (5),
$J=\lceil C_2 T\rceil$ for sufficiently large fixed $C_2$,
$$
 \begin{aligned}
 \|\Lambda W_{X,m}\|_1&\le L A,&
 \|(1-P_J)W_{X,m}\|_1&\le C L H,\\
 \|W_{X,m}-W_{Y,m}\|_{\rm HS}^2&\le C L H,&
 \sup_\theta\|P_X(\theta)-P_Y(\theta)\|_{\rm HS}^2
                                  &\le C L A/\beta\le C L H T^{-14}.
 \end{aligned}                                                       \tag{4}
$$
For the tail use (3) and keep the two short end blocks. Delete
the indicated $L H$ low inverse slots at each end. On the rest
$\|b^{-1}\|\le1/u_0$ and the Fourier row bound of frequency
trim §3 costs $C A e^{-c'J}/u_0$. Choose $C_2$ so that
$e^{-c'J}\le u_0\tau^3=\tau^{19/4}$. The projected response
is a contraction, giving the same trace conclusion by interlacing.
The Gaussian test gives total squared outer chord difference
at most $4 L A/\beta$. Apply fourth powers (7) on the two
outer blocks and use (3) with squared cost at most twice
its trace bound. For the symbols the depth-one-rate
calculation of two ends §4 costs $C L A/\beta+C A e^{-2c'd}$,
absorbed in (4). The last inequality follows because
$\beta^{-1}\tau^{-3}T^{14}\to0$. These steps are linear in $L$.

## 3. The physical integral

At this point the hypotheses of
[trace cancellation (1)–(6)](overlap_sewing_trace_dec20.md)
and [singular logarithms §§1–3](overlap_sewing_law_dec20.md)
hold with (1). For clarity use $Z,R$ of those notes for the
averages of the two background and two response unitaries.
The relative determinant is
$$
 K_{XY}=\frac{p_m}{\sqrt{p_{XX,m}p_{YY,m}}}
                      =|\det(R Z^{-1})|^{1/2}.
$$
All pairs on a common fiber are admitted. For level $L$ the
pointwise sum of positive singular logarithms of $R Z^{-1}$
is at most $C L H$, and $\mathbb E K_{XY}\ge e^{-C L a}$
for two independent draws from any one probability restricted
to that level. Indeed (4) supplies the trace and squared inputs,
including the symbol allowance $L H T^{-14}$. The weighted
minor argument of singular logarithms §1 uses exponent
$32+12\lceil\log_2(A/H)\rceil$ at Fourier weight $1/8$.
The two budgets are $L A,L H$, their ratio still $A/H$.
This also gives the positive log bound for $Z^{-1}R$ by
the opposite Gram product as in [source determinant §3](overlap_sewing_sources_dec20.md).
No lower bound is taken at an individual mixed pair.

Use the cut sum $B_y$ of absolute singular logarithms of
$R Z^{-1}$ and its mean $\overline B$ of singular logarithms
(1). At common $\xi$ the one-half measure $\nu_\xi$ uses
the open shifted gauge weight, its split factors and
$\sqrt{p_{XX,m}}$. Write $Z_\xi=\iint K_{XY}d\nu_\xi(X)d\nu_\xi(Y)$.
The last estimate implies
$\nu_\xi(L_X\le j)\le e^{C j a}\sqrt{Z_\xi}$ for every
integer $j\ge1$, including fibers of zero joint weight.
Summing levels with $\alpha=C_3 a$ sufficiently large gives
$$
       \left(\int e^{-\alpha L_X}d\nu_\xi(X)\right)^2\le Z_\xi .
$$
At $p_m>0$, $B_y/2$ is the positive sum minus $\log K_{XY}$.
Cancel $K_{XY}$ only there, use the last inequality on the whole
product and increase $\alpha$ by $C H$. The conditional expectation
of $\exp[B_y/2-\alpha(L_X+L_Y)]$ is at most one. Applying
the entropy inequality with (2), then tilting by a truncated
$\lambda\overline B$ as in singular logarithms (5), gives
$$
 \mathbb E_\rho\overline B\le C a+(2+C a/A)D_\rho,\qquad
 \boxed{\displaystyle\log\mathbb E_m e^{\lambda\overline B}
              \le C_\lambda a\quad(0\le\lambda<1/2).}              \tag{5}
$$
Here $a/A\to0$ and the tilted moment is taken under the original
positive one-Majorana probability.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
