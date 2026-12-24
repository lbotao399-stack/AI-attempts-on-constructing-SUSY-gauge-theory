# Normalizing the unconditioned thermal Majorana integral at higher precision

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Keep [the law and target](overlap_thermal_density_target_dec24.md)
and [the selected velocity (8)](overlap_thermal_density_selection_dec24.md)
at **5f793f259777c5f2d60cea43719b37b8ad0c9ab7**. Use
$V=N^4$, $N=32\cdot3^i$, $\ell=1+\log\beta$ and $0\le m\le1$.
Write $u=\beta^{-1}$ and $C_m(u)$ for the half product
with each singular value below $u$ raised to $u$.
Let $p_{m,\mathrm f}$ be the free thermal Pfaffian.
For the real integral $a(m)$ of
[overlap pressure (5)](../joint65_20261211/overlap_pressure_integral_dec12.md),
there is a fixed finite $K>0$ such that, with
$s_*=\ell^K\beta^{-9/5}$,
$$
 \boxed{\begin{aligned}
 \left|\log\frac{Z_m}{Z_{\rm g}p_{m,\mathrm f}}
                                  -\frac V\beta a(m)\right|
           &\le C V s_*,\\
 0\le\log\mathbb E_{\rm g}\sup_{0\le m\le1}
       \left(\frac{Z_{\rm g} C_m(u)}{Z_m}\right)^p
           &\le C_p V s_*,\qquad 1\le p<\infty,\\
 \left|\log\frac{Z_{m'}p_{m,\mathrm f}}{Z_m p_{m',\mathrm f}}\right|
           &\le C V(|m'-m|/\beta+s_*),\qquad 0\le m'\le1,\\
 0\le\log(Z_m/Z_0)&\le C V(m^2+s_*).
 \end{aligned}}                                                       \tag{1}
$$
The power $K$ can be taken independent of the fixed moment
order. Logarithmic powers in the preceding estimates come
from a fixed number of factors, sums over at most $C\ell$
scales and the two prescribed rectangle thresholds.
Use a single $K$ greater than their finitely many exponents
and $40$. This bound improves the change of law in
[corner pressure (1)](overlap_corner_pressure_dec19.md).
At exponentially small $m$ the direct ratio in
[physical pressure (2)](overlap_scale_pressure_dec22.md)
remains the stronger bound on the last line separately.

## 1. A preliminary bound for all the tilts

Let $t=\ell^2/H_+$, with $H_+$ the largest ternary power
through $\beta^{2/5}$. Write
$W(t)=F_m(t)-F_{m,\mathrm f}(t)$ and
$\widehat W=2W(t)-W(\sqrt2\,t)$.
For real $p$ denote the log moment
$\log\mathbb E_{\rm g}\exp(p\widehat W)$ by $\Lambda(p)$.
Take $P$ fixed, $|p|\le P$.
First with the **old** $s=\ell^{33}\beta^{-3/2}$,
$$
                |\Lambda(p)-pVa(m)/\beta|\le C_P V s .              \tag{2}
$$
On the event $\mathcal B$ of
[vertical trace (5)](overlap_vertical_trace_dec19.md) at $B=1$,
the difference of $\widehat W$ and $\log(C_m(u)/p_{m,\mathrm f})$
is at most $C V s_*$ since, with $q=\ell^4/\sqrt\beta$
in that estimate,
$$
 t^2\ell q^2+\ell q^4\le C(\ell^{13}\beta^{-9/5}
                                     +\ell^{17}\beta^{-2}).
$$
The same comparison with the old $W(t_0)$ of
[pressure variation (1)](overlap_pressure_variation_dec19.md)
costs $CVs$ there, $t_0$ the old height at side at most
$\beta^{1/4}/\ell^{10}$. Thus the two real exponents
$\widehat W$ and $W(t_0)$ differ by at most $CVs$ on
$\mathcal B$. On its complement use the all-field
[logarithm bound (1)–(2)](../joint65_20261211/transported_resolvent_dec12.md).
For each of the three expressions including the clip log
the absolute value costs at most
$C((1+E_{\rm tot})\ell^2+V\beta^{-4})$.
The pure log moment at $2P$ of that upper bound is at most
$C_P V\ell^2/\beta$ by the energy convexity argument of
corner pressure §1. Cauchy–Schwarz and
$\mathbb P_{\rm g}(\mathcal B^c)\le e^{-V\ell^4/\beta}$
bound every excluded integral at $|p|\le P$ by
$\exp(-V\ell^4/(3\beta))$. This is negligible compared
with $\exp(-C_P V/\beta)$, the lower bound for the old
moment by pressure variation (1). Both signs of comparison
therefore give (2).

Set $d\nu_p=\exp(p\widehat W-\Lambda(p))d\mathbb P_{\rm g}$.
By (2) at $2P$ and $P$ and Cauchy–Schwarz,
$$
 \nu_p(\mathcal E^c)
  \le\exp\big(\tfrac12\Lambda(2p)-\Lambda(p)-B V s/2\big)
  \le \exp(-V s)
$$
for the event [of the masked bound](overlap_thermal_density_masks_dec24.md)
if its fixed $B$ is sufficiently large depending on $P$.
It is the cancellation of the center in (2) that permits
this use of the smaller exceptional probability budget.
In particular no improved moment bound has been used here.

## 2. Closing the entropy estimate

Let $\mathcal H_p=p\Lambda'(p)-\Lambda(p)$ be the relative
entropy. By selected velocity (8) all three bounds there
apply to $\nu_p$. On $\mathcal E$ the link estimate (2)
of the masked bound gives
$$
 \beta^{-1}|\mathcal V\widehat W|
    \le C_P V\ell^C\beta^{-2}
$$
using $\|\mathcal V\|_\infty\le C\ell^C/\sqrt\beta$ and
$t\ge\ell^2/\sqrt\beta$. Else the inverse bound $1/t$
and the uniform Wilson gap give
$C V \ell^C/(\beta^{3/2} t)$, with $\nu_p$ probability
at most $e^{-Vs}$. Integrating the original Haar derivative
of the selected velocity, as in pressure variation (8),
gives
$$
 \beta\,\mathbb E_{\nu_p}\mathcal V E_{\rm tot}
  =\mathbb E_{\nu_p}\left(\operatorname{div}\mathcal V+
      \mathcal V\log\prod_{f\ {\rm faces}}w(U_f)
                           +p\mathcal V\widehat W\right).
$$
The shifted logarithms are smooth in the open gap
neighborhood. The gauge weight is smooth and flat on
the collar boundary, and the velocities are Lipschitz.
At each nonzero velocity every incident face has positive
collar near identity. The formula therefore uses no boundary
measure, even at $m=0$.

Combining the four estimates yields, uniformly in $|p|\le P$,
$$
 \left|\Lambda'(p)-V a(m)/\beta\right|
                \le C_P V s_*+\epsilon_\beta\mathcal H_p,\qquad
                      \epsilon_\beta\longrightarrow0.
$$
Convexity gives $0\le\mathcal H_p\le
p(\Lambda'(p)-\Lambda'(0))$ for **both** signs of $p$.
Using $\mathcal H_0=0$, absorb $P\epsilon_\beta\mathcal H_p$
at large $\beta$. Integrating in $p$ proves
$$
 \boxed{\displaystyle
 |\Lambda'(p)-V a(m)/\beta|\le C'_P V s_*,
 \qquad|\Lambda(p)-p V a(m)/\beta|\le C'_P |p| V s_*.}              \tag{3}
$$

## 3. Returning to the vacuum

On $\mathcal B$ use the $C V s_*$ comparison in §1 between
$\widehat W$ and the clip log, now with (3). The complement
costs the same exponentially small integral as in §1.
This gives the upper bound for $Z_m$ and the clipped $p$th
moment before normalization. For the lower bound use exactly
the event $\mathcal A$ of [corner frames (1)](overlap_corner_frames_dec19.md).
Then
$$
 \mathbb P_{\rm g}(\mathcal A\cap\mathcal B)\ge
          \tfrac12\exp(-C V\ell^{16}/\beta^2),\qquad
 \log(p_m/p_{m,\mathrm f})\ge\widehat W-C V s_*
                       \quad\text{on }\mathcal A\cap\mathcal B ,
$$
since $\ell^{17}/\beta^2\le s_*$. Cauchy–Schwarz gives
$$
 \frac{Z_m}{Z_{\rm g}p_{m,\mathrm f}}
 \ge e^{-C V s_*}\,
   \mathbb P_{\rm g}(\mathcal A\cap\mathcal B)^2\,e^{-\Lambda(-1)}
 \ge \exp\left(V a(m)/\beta-C'V s_*\right)
$$
by (3). This proves the first line of (1) and the pointwise
normalized bound in the second. As in corner pressure §1,
partition the increasing $\log Z_m$ into intervals of change at
most one, at most $C V+1$ by the free inverse square moment
and the first line. The clip is increasing by the circle
identity. Thus $e$ times the right-end ratio bounds the
ratio throughout an interval. The logarithm of the number
of endpoints is $o(Vs_*)$. Jensen and $C_m(u)\ge p_m$ give
the lower bound. The Lipschitz estimate on $a(m)$ gives the
third line, and the free inverse square sum and
$2m/\beta\le m^2+\beta^{-2}$ give the last. The lower
integral alone used $\mathcal A$. All ratios in (1) have
their original denominators.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
