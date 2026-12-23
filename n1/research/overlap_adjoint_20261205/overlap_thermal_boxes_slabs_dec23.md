# Axial intervals with an unrestricted number of physical boxes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14, D01, D04 and D10. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [pressure (1)–(6)](overlap_thermal_boxes_pressure_dec23.md)
at **9a18e27f886f8936449662f8bee265138af62607**. In particular
$m\ge a\beta^{-1/10}$ and $i\ge j$ with no upper bound.
Put $A=N^3$, $L=\lceil\beta\ell^2\rceil$. We prove
[gauge (1)–(2)](overlap_thermal_rows_gauge_dec23.md) uniformly
in this extended regime, using the same definitions and constants
independent of $N$:
$$
 \boxed{\begin{aligned}
 d_m(X_j)&\le C A\beta^{-1/8}\ell^{40},\\
 \sup_{\|F\|_\infty\le1}
       |\mathbb E_m F(W)-\int F\,dg|
          &\le C q^{3/2}\beta^{-1/16}\ell^{20}.
 \end{aligned}}                                                       \tag{1}
$$
Here $X_j$ denotes a slab beginning at any axial start,
$W$ on the second line consists of $q$ bond-disjoint straight
products of lengths between $L+2$ and one period, and $dg$
is product probability Haar. In particular the estimates
do not require $\log N=O(\beta)$. Two changes are needed.
A full $\log V$ cost for every long-range slot would now
be too large. Even a fixed price per level in a long binary
subdivision would obstruct taking the volume limit first.

## 1. An expansion with only short entries

Use disjoint arrays $X,Y$ of links at axial separation
$d\ge L/4$, $d\le N/2$, and denote the remaining links
by $W$ in the conditional arguments. The pure conditional
is a product. First let $d\le a^{-8}$. Keep
$k=\lfloor d/200\rfloor$, $M=\Gamma D_m$, its sign
truncation $M_0$ and $Q_c,J_c,F_c$ from
[filter (3)–(7)](overlap_spatial_filter_dec22.md).
The deterministic bounds there are uniform in $N$. They
use finite propagation, polynomial ball counts, the Wilson
gap, $\omega=s^{1/4}$ and $\omega d/\ell\to\infty$.
For the sea mass here the coefficients on the sign and
diagonal are $(1-m)/2$ and $(1+m)\Gamma/2$ respectively.
Use the product restriction $\mathcal G$ of filter §3
with (6) of pressure in place of its earlier probability.
Thus
$$
 \mathbb P_m(\mathcal G^c)\le e^{-c V\beta^{-2}s},\qquad
             \|M_0 Q_c-1\|_1\le C Vs\quad\hbox{on }\mathcal G .
$$
In fact each of the three local trace sums in that
restriction is nonnegative and bounded by the total
$\operatorname{Tr}F_c\le\operatorname{Tr}f(M)+CVe^{-c\omega d}$.
The norm $\|\cdot\|_1$ here is the trace norm.

Use the axial bins of [the determinant expansion §2](overlap_spatial_expansion_dec22.md)
with $r=\lceil C_1\ell/\omega\rceil$. Their index is the
distance from $X$ truncated at $d$, divided by $r$ and
rounded down. Denote absolute bin difference by $\delta$.
In $M_0Q_c-1$ set entries of $\delta>\lceil\beta^8\rceil$
to zero and call the remaining matrix $E$. The omitted row
and column sums are at most $e^{-c\beta^8}$ by the exponential
kernel in filter (7), since site distance is at least
$(\delta-1)r$. In particular, everywhere on the support,
$$
 \begin{aligned}
  \|(1+E)Q_c^{-1}-M\| &\le C(e^{-c k}+e^{-c\beta^8}),\\
  \left|\log|\det(1+E)|^{1/2}
              -\tfrac12\operatorname{Tr}J_c-\log p_m\right|
                       &\le E_d,\qquad
       E_d=C V(e^{-c\omega d}+e^{-c\beta^8}).                        \tag{2}
 \end{aligned}
$$
Indeed $\|Q_c^{-1}\|\le3$ and every singular value of $M$
is at least $m$. The relative perturbation therefore costs
at most $C m^{-1}(e^{-c k}+e^{-c\beta^8})$ per slot.
Since $k/\beta\to\infty$ and $|\log m|\le C\beta$, the
factor $m^{-1}$ is absorbed by decreasing $c$. Use also
the log determinant estimate for $Q_c$. No bound on
$V e^{-c k}$ is being assumed.

Multiply each retained entry of $E$ by $z^{1+\delta}$ and
call the determinant after adding the identity $F(z)$.
For fixed small $\gamma>0$,
$$
      \sup_{|z|\le e^\gamma}|F(z)|\le e^{C Vs}
                                    \quad\hbox{on }\mathcal G .
$$
Indeed each of the three signed differences $0,\pm1$ is a
trace-norm contraction by diagonal phase averaging. For
larger differences use $1+\delta\le3\,\mathrm{dist}/r$
and the same absolute sums beyond $r$, bounded by $s$ by
choice of $C_1$. This is the short part of expansion (3).
Put $K=\lceil C_2 Vs\ell\rceil$ and $F_*$ equal to the sum
of coefficients of degrees at most $K$ evaluated at one.
Cauchy's bound on the tail, followed by the absolute square
root, costs $C e^{CVs-\gamma K/2}$ on $\mathcal G$.

For the weight use
$$
     \mathbf1_{\mathcal G} e^{-\operatorname{Tr}J_c/2}
                     \le e^{C Vs\ell}p_{\max(m,\beta^{-1})}.
$$
Indeed on a real slot $x$, the filter uses
$\sqrt{x^2+\omega^2 f(x)^2}$ in place of $|x|$.
Relative to $\max(|x|,\beta^{-1})$ the log increase is at
most $C f(x)$ when $|x|\ge\omega$, and at most $C\ell f(x)$
when $|x|<\omega$ since then $f(x)\ge1/8$. Sum and use
filter (5) and the circle identity as in expansion §3.
By pressure (5) the integrated tail is consequently at most
$e^{-cK} Z_m/Z_{\rm g}$ for sufficiently large $C_2$.
The comparison is between the two restricted absolute
square roots with the common factor
$e^{-\operatorname{Tr}J_c/2}$, taking the absolute value
only after the sum in $F_*$.

## 2. The conditional mutual information at these distances

At fixed exterior the complex sum $F_*$ has separation
rank $R$ at most
$$
                \log(2+R)\le C(\log V+(r/d)\ell K).                 \tag{3}
$$
Use exactly [the separation argument §§1–3](overlap_spatial_separation_dec22.md),
blob **f602a64523044c3211d3535c1275aff49fde79a9**, with only
physical slots and short crossings. The first good cut
has at most $16rK/d$ crossings. The endpoint universe has
size at most $C(V/d)r(1+\beta^8)$, so the log of the subset
count is at most $C(1+rK/d)\ell$. The cut and the degree
records cost $C\log V$ once. This calculation uses no
upper bound on $\log V$: the conversion of the remaining
crossings' cost to $\beta$ in the older proof is unnecessary
here. Entries near a cut are independent of both sets by
the same $3k$ range and $4k$ link dependence. The bin
truncation is deterministic.

For precision set
$$
    g=\mathbf1_{\mathcal G} e^{-\operatorname{Tr}J_c/2}
                                |F_*|^{1/2}+e^{-V^2}
$$
and let $Q$ have density $g/\mathbb E_{\rm g}g$ under pure gauge.
By (2), the integrated tail and pressure (5),
$\mathbb E_{\rm g}g\le 3e^{E_d}Z_m/Z_{\rm g}$.
On $\mathcal G$ the event $g<e^{-E_d}p_m/2$ has
$\mathbb P_m$ probability at most $2e^{E_d-cK}$ by the
same tail estimate. Since $E_d=o(Vs)$ uniformly, this
and the cost of $\mathcal G^c$ total at most
$C e^{-c V\beta^{-2}s}$. Off that exceptional event the
log of $d\mathbb P_m/dQ$ is at most $2E_d+\log 6$.
On it the added constant gives the upper bound
$V^2+E_d+\log 3$ since $p_m\le1$. As $V\ge a^{-4}$,
$$
                  D_{\rm KL}(\mathbb P_m\Vert Q)\le 2E_d+C .
$$
The product restriction and local trace in $g$ factor at
fixed exterior. Apply [the rank inequality (2)](overlap_spatial_information_dec22.md),
blob **1a2c0a7e12811a90cb1242599fe0381d7816658d**,
to the conditional densities. Dropping the marginal
divergence of $W$ gives for mutual information averaged in
the original law
$$
   I_m(X:Y\mid W)\le C\left[E_d+\log V+(r/d)\ell K\right].           \tag{4}
$$

## 3. Arbitrarily distant cuts

For $d>a^{-8}$, use the uniform estimate
$$
          I_m(X:Y\mid W)\le C V e^{-c m^2\sqrt d}.                    \tag{5}
$$
Here the **positive** mass is essential. Set
$h=\lfloor\sqrt d/20\rfloor$. Truncate the sign at $h$
terms to obtain $M_0$, now with singular values between
$m/2$ and two. For the real matrix function in
$\log p_m=\operatorname{Tr}\log(M^2)/4$ use
$$
 \frac14\operatorname{Tr}
  \left[(\log4)1-
      \sum_{\substack{1\le l\le h\\{\rm log\ series}}}
                    (1-M_0^2/4)^l/l\right].
$$
Changing the singular values costs $C V e^{-ch}/m$.
The remaining series costs at most $C V m^{-2} e^{-c m^2 h}$
by the geometric tail. Since $m^2\sqrt d\ge a^{-2}\beta^{-1/5}$,
these factors give the bound on the right of (5) with
smaller $c$. Each traced term is a sum over sites of paths
of length at most $4h^2<d$, hence depends on at most one
of $X,Y$ besides $W$. The exponential of the truncation
therefore gives a product tilt of the pure conditional.
Its normalized log ratio to the actual conditional is bounded
by twice the uniform log error. The product of the actual
marginals minimizes the divergence to product laws. This
proves (5) without a term growing as the log of the number
of sites.

## 4. Summing to the single slab

Use the binary interleaving of [conditional information (5)–(6)](overlap_spatial_information_dec22.md).
The root price after division by the number of slabs and
by $A$ is at most $C Ls$ from (5) of pressure. For the cuts
with $d=2^p L\le a^{-8}$ the number of levels is at most
$C\beta$. The weights before division by $A$ are at most
$16d/N$ and sum to at most one when using their exact
values. Hence (4) contributes after division at most
$$
 C\left[\frac{\log V}{A}+
       \beta r\ell K/V+a^{-8}e^{-c\beta^8}
       +\sum_{\substack{p\ge0\\{\rm dyadic\ distances}}}
                    2^p L e^{-c\omega 2^p L}\right]
                   \le C'\beta^{-1/8}\ell^{40}.
$$
Indeed $\log V/A$ is uniformly small for $N\ge1/a$ and
$\beta r\ell K/V\le C\beta s^{3/4}\ell^3$.
For the remaining levels sum $C d e^{-c m^2\sqrt d}$
from (5) over dyadic $d>a^{-8}$. The first possible term
is bounded by $C a^{-8}\exp(-c a^{-2}\beta^{-1/5})$
and successive terms decrease by a factor at least two
eventually. There is no residual factor $\log N$.
Since $Ls$ is also covered, translation invariance gives
the first line of (1). Apply gauge §2 with the expected
face bound of pressure §3 to get the second. The same
designated replacement gives [the single-use bound (4)](overlap_thermal_rows_frames_dec23.md)
for a moving interval. This includes both the temporal
and spatial directions with the original spin signs.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
