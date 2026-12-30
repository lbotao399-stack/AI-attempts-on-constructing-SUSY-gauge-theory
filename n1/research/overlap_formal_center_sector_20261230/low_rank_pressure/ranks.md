# Deletions, quantiles and the unclipped normalization

Use the [README](README.md) conventions. At a fixed side let
$x=Aa\rho^2$, $T_j=xj^{-5/2}$, $B_j=x^j/(j!)^{5/2}$,
$H_j=\prod_{i>j}\sigma_i$, $K=6V$.
Write $C(t)=C_0(t)$ for the constant floor and
$\mathcal C(x)=\prod_{j=1}^K\max(\sigma_j,T_j)$ for the requested
decreasing floor. Put $I(x)=\int\mathcal C(x)d\mu_B/z_h$.
Here $h$ is the fixed parity and $s$ the actual number of zero skew
pairs. All integrals below use the original pressure. We use
$b=s_*/4$, $M=V\beta^{-3-1/100000}$ of [pressure](pressure.md).

## 1. Actual integral estimates

Write $Z_r=\int H_r d\mu_B$ and $D_r=B_r Z_r/z_h$.
For $r<h$, $Z_r=0$. For $r\ge h$ we have $Z_r\ge z_h>0$ since
all slots are at most one. For any $0<w'<b$ let
$n(t)=\#\{i:\sigma_i\le t\}$, $\lambda=\log(b/w')$. Then
$$
 \boxed{\quad
 \frac1{z_h}\int H_r\,e^{\lambda(n(w')-r)_+}d\mu_B
       \le b^{h-r}e^M,\qquad
 \frac1{z_h}\int\mathcal C(x)\,e^{\lambda n(w')}d\mu_B
       \le b^h e^M\quad (x\le w').\quad}                           \tag{R1}
$$
The first inequality holds without the restriction on $x$.
Each of the first $r$ slots costs at least $b$ in $C(b)$.
For each retained slot through $w'$ the constant clip pays at
least $b/w'$ times its raw value. In the second inequality it
pays the same factor for **every** such slot since $T_i\le w'$.
Other slots can only increase. Apply (P2). These product steps
are RankPressure.deletion and RankPressure.clipped in Lean, in
squared, denominator-cleared coordinates.

In particular for every fixed $r\ge h$,
$$
 1\le Z_r/z_h\le (4/s_*)^{r-h}e^M.                                 \tag{R2}
$$
The log on the right is $M+(r-h)((19/25)\log\beta+O(1))$.
The underlying cost $M$ can itself be replaced by
$CV\ell^C\beta^{-3-3/200000}$ by keeping (D) in (P1).
There is a stronger fixed-rank option on 23 labels. When some
literal axis is unused, choose it as time. Then $h=0$ and
F/sheet/split §4 lines 171–185 on the **same replicated spatial
label** gives, for $v=\exp[-K_0N(1+\log N)]$,
$\log(Z_{B,v}/z_0)\le CE$ with $E=N^3\ell\beta^{-3/8}$.
Here $z_0$ belongs to that label. Since $v^r H_r\le p(v)$,
$$
       \log(Z_r/z_0)\le CE+K_0 r N(1+\log N).                      \tag{R3}
$$
For the zero label alone A/overlap_spin_pressure_dec25 (7) gives
also $C N^3(\log\beta/\beta)^{6/7}
[1+(6/7)\log(\beta/\log\beta)]+rN^2$ by taking $v=e^{-N^2}$.
Take the least available bound. The unused-axis count is
$4\cdot8-6\cdot2+4-1$. No change of spin or assumed comparison
of normalized sector weights enters (R3).

For $r\ge h$ the factorial cost gives
$$
 D_r\le b^h e^M
       \left(\frac{e^{5/2}x}{b r^{5/2}}\right)^r\qquad (r>0).
$$
Put
$$
          J=\left\lceil\frac{M}{10\log N}\right\rceil .
$$
For fixed $A>0$ the log base on $r\ge J$ is at most
$-(11-o(1))\log N$, since $\log J=(4+o(1))\log N$ and
$x=A d\rho^2/N$. Summing the geometric majorant gives
$$
                \sum_{r\ge J}D_r\le e^{-M/20}                      \tag{R4}
$$
eventually. This also bounds the contribution to $I$ with maximizing
rank at least $J$. By L/lists (6) and (9), with its fixed additional
factors and its exceptional set, the physical ordinary low lists of
such ranks cost $O_{d,A}(e^{-M/20})$. In L/lists (11) one may
therefore replace its old $J$ by this $J$, smaller by order
$\ell^{33}\beta^{3/2+1/100000}$. The new $J$ still diverges.

## 2. A quantitative restriction even at the first missing rank

Take either the law $\nu_r=H_r\,d\mu_B/Z_r$ for $r\ge h$ or
the law $\eta_x=\mathcal C(x)d\mu_B/(I(x)z_h)$ with $x\le w'$.
Since $I(x)\ge x^h$, (R1) gives
$$
 \begin{aligned}
 \nu_r\{n(w')\ge r+k\}
     &\le\exp(M+(r-h)\log(1/b)-\lambda k),\\
 \eta_x\{n(w')\ge k\}
     &\le\exp(M+h\log(b/x)-\lambda k).
 \end{aligned}                                                       \tag{R5}
$$
One can take $w'=w=a\beta^{-1/40}$ or $w'=\sqrt a$ at fixed $A$
for large $N$. Both give $\lambda\asymp\log N$. For example at
$r=h+2$, (R1) bounds the contribution to the **original**
$Z_r/z_h$ from $n(w')\ge r+\lceil 3 M/\lambda\rceil$ by
$b^{-2}e^{-2M}$. No assumption on $s=h$ is used.

An analogous tail holds under the original coefficient density
$c_{h+2k}d\mu_B/\int c_{h+2k}d\mu_B$ for $0\le k\le cV$ with
a sufficiently small absolute $c>0$. By A/spectral_mass and
P/degree, after the $h$ forced slots there are $m_0=3V-h$
quartets with squared heights $u_i$, and $h$ remaining unit skew
slots. Each quartet contributes $u_i+(1-u_i)m^2$.
At the field level
$$
 c_{h+2k}\le {m_0\choose k}H_{h+2k}.
$$
On $s=h$ the Wilson trace estimate of P/envelope just before (6)
gives $4\sum(1-u_i)\ge 12V/98-2h$ for $N\ge4$.
Consequently at least $\lfloor c_1 V\rfloor$ quartets have
$1-u_i\ge c_1$ for some absolute $c_1>0$.
Using just their subsets gives
$c_{h+2k}\ge c_h c_1^k{\lfloor c_1 V\rfloor\choose k}$
when $k\le c_1V/2$, trivially also on $s>h$.
The ratio of the binomials costs at most $C^k$ by the falling
products. Thus the first line of (R5) with $r=h+2k$ holds for
this law with an extra $Ck$ in the exponent (use a distinct
tail variable in place of $k$ there). This comparison respects
the dependence of the coefficients at the same links.

Here is a local consequence. Under any of these three probabilities
with $r$ or $k$ fixed and $A>0$ fixed, Jensen on the exponential
moments above gives
$\mathbb E\,n(\sqrt a)/V\le C\beta^{-4-1/100000}$.
In particular, for $0<y\le C_d a$,
$$
 B_y=y^2(D^\dagger D+y^2)^{-1},\qquad
 \mathbb E\operatorname{Tr} B_y/V\le C\beta^{-4-1/100000}.
$$
Indeed there are $2n(\sqrt a)$ complex slots below or at this
threshold and each higher slot contributes at most $C_d^2 a$.
The site traces have equal means. A translation changes the
representative by an exact cochain, undone by a link sign, and
moves spin seams by site signs. The three densities are spectral
and all site traces are invariant under these conjugations.
For any unit column $v(U)$ supported in a prescribed cube of side
at most $\beta^{1+1/1000000}$, positivity bounds its quadratic
form by the full trace on that cube. Thus
$$
              \mathbb E\,v^\dagger B_y v
                   \le C\beta^{-6/1000000}\longrightarrow0.        \tag{R6}
$$
This is uniform even for adaptive columns in that cube. No whole
physical source row or inverse moment bound follows. The estimate
is normalized within the indicated law, so it does not cancel
an unknown $Z_r/z_h$.

## 3. What remains at fixed rank

Let $r=h+2j$, $1\le j\le m_0$. Restoring the last removed quartet
gives exactly
$$
       \mathbb E_{\nu_r}\sigma_r^2=\frac{Z_{r-2}}{Z_r},\qquad
       D_r=x^h\prod_{i=1}^j
            \frac{T_{h+2i-1}T_{h+2i}}{\mathbb E_{\nu_{h+2i}}\sigma_{h+2i}^2}.
                                                                    \tag{R7}
$$
All factors use their own probability. A missing quartet at zero
contributes zero to the numerator of the corresponding expectation
and can still contribute to its denominator. No division by a
field-dependent $c_h$ was made. Opposite parity ranks strictly
between $h$ and $K$ satisfy $H_r^2=H_{r-1}H_{r+1}$ pointwise by the
duplicate slots, hence $D_r\le(1+1/r)^{5/4}\sqrt{D_{r-1}D_{r+1}}$
by Cauchy–Schwarz. When $h=1$, $H_K=H_{K-1}=1$ by the leftover unit.
In particular (R2) at $h+1$ improves to $b^{-1}e^{M/2}$ and
$D_{h+1}\le 2^{5/4}x^{h/2}\sqrt{D_{h+2}}$.
For the first quartet the exact threshold for bounded $D_{h+2}$
is a lower bound of order $x^{h+2}$ on
$\mathbb E_{\nu_{h+2}}\sigma_{h+2}^2$. Here (R2) only supplies
$b^2 e^{-M}$. An estimate under the leading probability alone
would miss all $s=h+2$ fields in $Z_{h+2}$.

There is also a localization test at any record rank.
For $1\le k\le r-h$, if $D_r\ge D_{r-k}$,
$$
 \nu_r\{\sigma_{r-k+1}>L T_{r-k+1}\}\le L^{-k}\qquad(L>1).
$$
Indeed the last $k$ omitted slots restored to $H_r$ cost at least
$L^k B_r/B_{r-k}$ on that event. Independently, if $1\le k\le K-r$ and
$D_r\ge D_{r+k}$, then
$\nu_r\{\sigma_{r+k}<T_{r+k}/L\}\le L^{-k}$
by the reverse estimate $H_r\le L^{-k}(B_{r+k}/B_r)H_{r+k}$
there. Both estimates are valid at arbitrary ties by using the
displayed strict inequalities. A maximum over the integrated
ranks therefore forces both types of quantile localization
wherever the respective neighboring ranks exist.

## 4. Equivalent fixed-budget test using only two counts at each rank

First, for each field one has the exact minimum
$$
  \mathcal C(x)=\min_{t>0} C(t)
     \prod_{j=1}^K\max(1,T_j/t)
      =\min_{t>0} C(t)\max_{0\le k\le K}(B_k/t^k).
$$
The upper bound at each $t$ follows by multiplying
$t\max(\sigma_j,T_j)\le\max(\sigma_j,t)\max(T_j,t)$.
If $k$ is the last index with $\sigma_k\le T_k$ (zero if none),
the intervals $[\sigma_k,\sigma_{k+1}]$ and $[T_{k+1},T_k]$
intersect. At the ends use $\sigma_0=0$, $T_0=\infty$,
$\sigma_{K+1}=\infty$, and extend $T$ by one positive term.
Every $t$ in the intersection lies between each pair of arguments,
so all inequalities are equalities. The last maximum simply
selects the prefix with $T_j\ge t$. See RankPressure.split_price
and RankPressure.split_exact for the product algebra. The minimizer
may depend on the links. Taking a single minimum after integration
would supply only an upper bound.

For $t>0$ set $Q(t)=\int C(t)d\mu_B$ and
$\mathbb P_t=C(t)d\mu_B/Q(t)$, a positive constant-floor law.
For $0\le k\le K$ take $t_k=T_{k+1}$ (extend the formula to $K+1$)
and
$$
 E_k=\{n(T_k)\ge k,\ n(T_{k+1})\le k\},
$$
omitting the first test at zero. These events partition the fields.
The last rank satisfying $\sigma_k\le T_k$ is used if there is a
tie, with zero if none. On $E_k$, $\mathcal C(x)=B_kH_k$ and
$$
  t_k^k H_k\le C(t_k)\le T_k^k H_k \quad(k>0).
$$
The tail factors agree, and the first $k$ clipped slots belong to
$[t_k,T_k]$. At zero $C(t_0)=H_0$ on $E_0$. This is the content
of RankPressure.shell after clearing denominators. Since
$(T_k/t_k)^k\le e^{5/2}$, the exact comparison is
$$
 I(x)\ \le\ \sum_{k=0}^{K}
     \left(\frac{(k+1)^k}{k!}\right)^{5/2}
     \frac{Q(t_k)}{z_h}\mathbb P_{t_k}(E_k)
   \ \le\ e^{5/2} I(x).                                            \tag{Q1}
$$
The same comparison holds restricting both sides to any set of
ranks. The part $k\ge J$ of the sum costs at most
$e^{5/2-M/20}$ by (R4). The two counts use the **same** links.
The factor $Q(t_k)/z_h$ can itself be recovered from count means:
$$
       \log\frac{Q(t)}{t^h z_h}
          =\int_0^t(\mathbb E_{\mathbb P_y}n(y)-h)\,\frac{dy}{y}.
                                                                    \tag{R9}
$$
At fixed cutoff the fieldwise derivative in $\log y$ of $C(y)$
is $C(y)n(y)$ almost everywhere, also with exact zeros. On compact
positive intervals boundedness and absolute continuity allow
integration and Fubini. At the lower endpoint
$C(y)/y^h\to H_h$ dominated by one for $0<y\le1$, proving (R9).
This argument does not exchange the endpoint with a cutoff limit.

Thus one can test the original scalar at each fixed budget by
joint counts under constant positive floors and their integrated
mean excess, with a universal factor and no full-mass substitution.
Neither (R5) nor (R6) supplies the missing small-rank control
of (R7) or the remaining sum in (Q1). We have no divergence
example for the actual clipped criterion.
