# The counting error below the two-thirds power

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the original vacuum estimate (1)](overlap_thermal_density_pressure_dec24.md)
at **9c5f69a987dc0afccdc303acec96537edbf8aba3**. Keep
$0\le m\le1$, $u=\beta^{-1}$, $s_*=\ell^K\beta^{-9/5}$
there, $\ell=1+\log\beta$, $V=N^4$ and the original thermal
adjoint half overlap $D$. For $t\ge0$ write
$\Pi_t=\mathbf1_{\{|D|\le t\}}$, counting all complex slots
including zeros. Put
$$
 \epsilon=(s_*/\beta)^{1/4},\quad
 \rho=\ell^5\epsilon=\ell^{5+K/4}\beta^{-7/10},\quad
                         \alpha=\sqrt{\ell/\beta}.
$$

## 1. Unrestricted probabilities and source deletions

For each fixed $B>0$ there is a single event $\mathcal E_*$
such that
$$
 \boxed{\begin{aligned}
 \int_{\mathcal E_*^c}p_m^{[k]}\,d\mu_\beta
     &\le e^{-BV s_*}Z_m,\qquad 0\le k\le V s_*/\ell,\\
 \int_{\mathcal E_*^c}p_{2j}\,d\mu_\beta
     &\le e^{-BV s_*}P_{2j},\qquad 0\le j\le j_{\rm f}(1/2).
 \end{aligned}}                                                       \tag{1}
$$
The first product deletes the smallest $k$ singular slots in
the original half product, with $k$ integral. The second uses
the coefficients of $m^{2j}$ in $p_m,Z_m$ and the free mean
quartet mark count of [corner pressure §2](overlap_corner_pressure_dec19.md),
with the same quartet hypothesis. The first line is independent
of coefficient extraction.

In detail the lower bound on $m^{2j}P_{2j}/Z_m$ at
$j_{\rm f}(m)=j$ in corner pressure (3) holds with $s_*$
in place of $s$. For $j\le C_0 V s_*$ the middle-interval
event there has vacuum probability at least one half by the
new second moment and its pure exceptional bound $e^{-cV}$.
Its lower coefficient bound $(cV)^j/j!$ in $p_0$ units,
$m^2\ge c'j/V$ for positive $j$ and
$\log(Z_m/Z_0)\le C V(m^2+s_*)$ cost at most $C' V s_*$
in negative log. At $j=0$ this ratio is one at $m=0$.
For $j>C_0 V s_*$ the centered tilt cost for $|z|\le1$
is at most
$$
 C j z^2+C V(m|z|/\beta+s_*)\le C'(jz^2+Vs_*),
$$
using vacuum (1) at $m$ and $m e^{z/2}\le1$, $Vm^2\le Cj$
and $\beta^{-2}\le s_*$. The two conditional mean bounds,
the tilt to the exact conditional integer mean and the
consecutive-support bound of corner pressure §2 now apply
with $\sqrt{Vs_*/j}$, variance at least $c j$ throughout
the unit tilt interval on the middle event, and
$\log V=o(Vs_*)$. Taking $C_0$ sufficiently large gives
$m^{2j}P_{2j}/Z_m\ge e^{-C V s_*}$. For real links positivity
then gives
$$
    p_{2j}/P_{2j}\le e^{C V s_*}p_m/Z_m
$$
at the matching mass. No complex contour is needed for (1).

Apply [the pure translated estimate (1)](overlap_path_law_dec20.md)
with additional log budget $A V s_*$, $A$ sufficiently large
after $B$. Since $N^3\ell=o(Vs_*)$ and the union over sides
and integer thresholds costs $O(\ell)$ in log, the event
with the bounds (3)–(4) there at $s_*,\epsilon$ has pure
failure probability at most $e^{-A V s_*/2}$.
Use $p_m^{[k]}\le u^{-k/2}C_m(u)$ and Cauchy–Schwarz with
vacuum (1). The log cost is at most
$k\ell/2+C V s_*-A V s_*/4$. Use the preceding coefficient
inequality for the second line. This proves (1). A rank-$k$
update of norm at most $b$ in the first line costs at most
the additional factor $(1+b)^{k/2}$ by the same min–max
argument as translated tails §2. In particular the
fixed-resolution terminal top there retains the estimate in
its own normalization, decreasing $B$ by one if necessary.

## 2. Low spectral projection on the actual lattice

On $\mathcal E_*$ we have
$$
                   \boxed{\operatorname{rank}\Pi_t
                         \le C_B V(t^4+\rho^4),\quad t\ge0.}         \tag{2}
$$
At $\rho\le t\le t_0$ use
$\eta_t=\ell^2\alpha/\sqrt t+\rho/t$, with $t_0>0$ small and
fixed. The two bounds in [physical spectrum (2)](overlap_path_spectrum_dec20.md)
hold with these parameters, in particular
$$
 \boxed{\displaystyle
 \left|\frac{\operatorname{rank}\Pi_t}{V t^4}-\frac6{\pi^2}\right|
      \le C_B\left(\sqrt{\eta_t}+t^2+\frac1{Nt}\right).}            \tag{3}
$$
Both bounds and the displaced kernel estimate hold after
expectation in the actual normalized laws in (1) with $k=0$,
and in the stated terminal probability. For example the free
counting coefficient follows at $t=\beta^{-17/25}$, since
$\rho/t=\ell^{5+K/4}\beta^{-1/50}$ there.

Here are all changes of scale in that derivation.

* Take the largest dyadic $R\le1/\epsilon$.
  Then $CR\le\beta$ eventually for each fixed $C$,
  $\ell^2\alpha\sqrt R\to0$, and $1/R<2\epsilon$.
  Thus all sorting rectangles in [color rows §§2–3](overlap_path_rows_dec20.md)
  satisfy the new translated estimate. The small uniform
  part $C\alpha\sqrt R$ still permits the same normalization
  threshold. The other part on a segment of length $h\le R$
  costs $C_B\ell^2 h\epsilon$ in fourth mean, by the unchanged
  dyadic sum with $O(\ell)$ levels.
* In [the Hermitian extension (1)–(7)](overlap_path_lift_dec20.md)
  the uniform contribution $C\ell^3\alpha^2$ to the bond
  averages is absorbed by $C\ell\alpha/\sqrt h$ since
  $\ell^2\alpha\sqrt R=o(1)$. The eighth mean squared on
  single bonds is at most $C_B\ell^2\epsilon$ since
  $\alpha^2\le\epsilon$ and the clipped remainder is bounded.
  The free $\Lambda^{-4}$ diagonal is bounded by $C\ell$
  for $t\ge\rho$, and $Rt\ge\ell^5/2$. Thus the telescoping
  hop bound still has small part $C\ell^2\alpha/\sqrt t$
  and fourth norm of the remainder at most
  $C_B V^{1/4}\ell^{4+1/4}\epsilon\le C_B V^{1/4}\rho$.
  The two-insertion integral uses the same eighth mean,
  so both lines of (6) there hold at the new scales.
* In physical spectrum §§2–3 one has
  $\ell^2\alpha/\sqrt\rho=\ell^{-K/8}\beta^{-3/20}\to0$.
  The discarded part of the weighted form has rank at most
  $C_B V\rho^4$ by the fourth norm. With $n=\operatorname{rank}\Pi_t$
  the compression bound on the free copies gives
  $$
   \sqrt n\le C_B\left(\sqrt{V t^4}+
        (\ell^2\alpha/\sqrt t)\sqrt n+V^{1/4}\rho\,n^{1/4}\right).
  $$
  Absorb the middle term and apply Young to the last.
  For $t<\rho$ use monotonicity at $\rho$ and above one
  use the dimension $12V$. This proves (2).
  The leakage and band comparison of physical spectrum §4
  now give (3) and its displaced kernel bound, since for
  fixed $D_*$ one still has $D_*/t\le R$ eventually.
  The normalized exceptional cost for (3) is at most
  $C t^{-4}e^{-B V s_*}$ by (1).

In particular the fourth-power error in (2) is
$\ell^{20+K}\beta^{-14/5}$. It is $o(\beta^{-8/3})$ and
$\rho^3=o(\beta^{-2})$. At the physical height this estimate
by itself is weaker than [the actual exponential count](overlap_scale_sources_dec22.md).
The improvement concerns the intermediate bands.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
