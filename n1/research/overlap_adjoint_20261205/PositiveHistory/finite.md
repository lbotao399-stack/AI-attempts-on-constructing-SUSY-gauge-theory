# From the actual ordered field to a sharp integral

[Issue 305 and input](README.md). Li Botao, operator.
OpenAI Codex GPT-6 `/root`, author, 29 December 2026 UTC.

## 1. One probability on the original history

Take [the actual stage](../../mass_gap_u1_post_map140_actual_sources_20261229/XuGap/ActualU1ResidualStageDec30.lean).
Use the original equal even side, four AP seams, adjoint links,
one Majorana field, product Haar measure, smooth positive-type
collar, Wilson weight and ordered Berezin conventions of U01.
The spacing is $a$, $m=a\rho$ with $0\le m\le1$,
$D_m=m+(1-m)D$ for the half-overlap $D$, and $C=-J_{\rm spin}\Gamma$
is the original charge matrix. In particular $C^{-1}=-C$.

[SeaHistory](SeaHistory.lean) takes a measurable link map on a
history with product Haar as its pushforward. Its base measure
is the history **before** the gauge density. Multiplying by
`gaugeDensity` gives exactly $d\mu$ of [Start §3](../../mass_gap_d01_vanishing_sea_mass_20261229/start.md).
There is no second gauge factor. Write $p_m=\operatorname{Pf}(CD_m)$,
$\mathcal Z_m=\int p_m\,d\mu$ and $[Y]_m=\int Y\,d\mu/\mathcal Z_m$.
[SeaStage](SeaStage.lean) proves for the literal `s.Z` and `s.read`

$$
   \operatorname{Im}\mathcal Z_m=0,\qquad
   \operatorname{Re}\mathcal Z_m>0,\qquad
   [p_m]_m=1 .
   \tag{1}
$$

At $m=0$ use `actual_partition_pos`. At $m>0$ use `massZ_pos`.
For the latter case $\mathbb E_m Y=[p_mY]_m$ is a probability
expectation. Off the support of the gauge density, the weighted
pointwise equality holds with both sides zero. On its support
$D_m$ is invertible and $p_m\ne0$.

For the ordered even word $f$ use the last two rows $u,v$ in
that order. The equation of motion on the source row
$vD_m^{-1}C^{-1}$ gives the pair $vD_m^{-1}C^{-1}u^T$.
Each earlier row paired with $v$ gives one minus with $u$ replacing
that row in place. At the empty list the value is $p_m$.
Thus every pairing has **one** $p_m$ outside its product.
[SeaRecursion](SeaRecursion.lean) derives the recursion from
`field_contact` on `majoranaMatrix`. [SeaPairs](SeaPairs.lean)
uses positions as labels even when rows coincide. The recursion
has $2r-1$ branches at length $2r$. Its signed factors are `entries`.

The physical equation row tested on $g$ is $a\sqrt a\,gD_m$.
The corresponding dual is $a\sqrt a\,gC^{-1}$. Against a bare
field row tested on $u$ the incident coefficient is

$$
 (a\sqrt a)(a^2\sqrt a)\,g C^{-1}u^T=a^4g C^{-1}u^T .
 \tag{2}
$$

[SeaContact](SeaContact.lean) keeps each earlier incident term with
the same replacement sign, proves the integrated recurrence for
fixed rows, and proves the pointwise one with arbitrary spectator
rows at the given links. Odd and overfull uncut readings vanish.
The unfiltered word is alternating. A cancellation from repeated
rows is used only after respecting their marking. At zero mass
`zero_saturation` returns the original continuous request on
its Haar integral, without dividing by $p_0$ on a draw.

## 2. All heights on the same links

For each distinct singular height $c$ of $D$, let $E_c$ be its
whole orthogonal projector. [SeaSpectrum](SeaSpectrum.lean) and
[SeaEndpoints](SeaEndpoints.lean) give

$$
 \begin{aligned}
 \sum_{\substack{c\\\mathrm{distinct\ heights}}}E_c&=1,
 &E_cE_b&=0\quad(c\ne b),\\
 D_m^*D_m&=m^2+(1-m^2)D^*D,
 &d_c^2&=m^2+(1-m^2)c^2,\\
 E_cD_m^{-1}&=D_m^{-1}E_c,
 &C^{-1}E_c^T&=E_cC^{-1}.
 \end{aligned} \tag{3}
$$

The inverses in this section require $m>0$. Distinct $c$
give distinct massive heights $d_c$ for $m<1$. At $m=1$ only
the original decomposition is intended. In a pair the two
endpoint marks give zero unless equal. Between pairs the marks
remain independent. If present, $c=0$ has $d_0=m$.

For $2r$ ordered rows, `stage_exact` proves that the expectation
of the signed sum over pairings and over all $r$-tuples of
distinct-height **labels** equals the actual `s.read` on every
continuous unfiltered request. A tuple may repeat any label.
`stage_spectral` also permits history-dependent rows when the
undivided normalized density is integrable. Its integrability
proof is the equivalence for the true density change.
No measurability of an eigenbasis is needed in this identity.

For the counting norm of a row $f$,
$\|f\|^2=\sum_{i\ \mathrm{site,\ spin,\ color}}|f_i|^2$.
Use $K_m=(1-D)D_m^{-1}$. The actual circle identity and
normality give $D+D^*=2D^*D$ and

$$
 \begin{aligned}
 D_m^{-1}&=1+(1-m)K_m,\\
 D_m(K_m+K_m^*)D_m^*
   &=(1-D)D_m^*+D_m(1-D)^*=2m(1-D)(1-D)^*,\\
 \operatorname{Re}(fK_m f^*)&=m\|fK_m\|^2,\\
 \|xD_m\|^2&=m^2\|x\|^2+(1-m^2)\|xD\|^2,\\
 \|x(1-D)\|^2+\|xD\|^2&=\|x\|^2 .
 \end{aligned} \tag{4}
$$

Set $x=fD_m^{-1}$. Subtract the fourth line from $\|x\|^2$
and use the last line. [SeaEnergy](SeaEnergy.lean) and
[SeaCentered](SeaCentered.lean) yield

$$
 \boxed{\quad
 \|fD_m^{-1}\|^2=\|f\|^2+(1-m^2)\|fK_m\|^2,\qquad
 \|fD_m^{-1}\|\le \|f\|/m .
 \quad} \tag{5}
$$

## 3. Joint sharp error

Use the raw entry $vE_cD_m^{-1}C^{-1}u^T$ of (3).
Apply Cauchy–Schwarz to the projected rows and Parseval to
the two sums in [SeaNorm](SeaNorm.lean). The charge is unitary.
Writing $v',u'$ for the comparison rows, use skew symmetry
after telescoping the first end. This gives

$$
 \begin{aligned}
 \sum_{\substack{c\\\mathrm{heights}}}|vE_cD_m^{-1}C^{-1}u^T|
 &\le\|vD_m^{-1}\|\|u\|,\\
 \sum_{\substack{c\\\mathrm{heights}}}
  |vE_cD_m^{-1}C^{-1}u^T-v'E_cD_m^{-1}C^{-1}(u')^T|
 &\le\|(v-v')D_m^{-1}\|\|u\|+\|(u-u')D_m^{-1}\|\|v'\| .
 \end{aligned} \tag{6}
$$

Use the `from_rows` hypotheses of [SeaBound](SeaBound.lean).
Let $R$ bound every original and comparison row norm on
admitted draws. For each position require
$\mathbb E_m\|(f-f')D_m^{-1}\|^2\le M^2$ with $M>0$,
including integrability. Let $W$ bound the modulus of the common
multiplier on a pairing and its full height tuple. Keep a common
finite cell set on each draw. Both its membership map and the
multiplier can depend on the pairing and the full draw.
Assume measurability of the resulting prices and variations.

For one pair the integrated price is at most $2RM$ by (6)
and $2Mx\le x^2+M^2$. The sum of the two absolute entries on
every other line costs $2R^2/m$ pointwise. Expand the product
difference once for each changed line. For a pairing the
independent sums factor after the norm bound. Summing the
pairings **inside** each cell and using the triangle inequality
gives, with $Y,\widetilde Y$ the undivided, weighted cell readings,

$$
 \boxed{
 \left[\sum_{\substack{b\\\mathrm{cells}}}
       |Y(b)-\widetilde Y(b)|\right]_m
 \le (2r-1)!!\, W\, r(2RM)
                 \left(\frac{2R^2}{m}\right)^{r-1}
 }\qquad(r\ge1). \tag{7}
$$

Here $(2r-1)!!$ counts the pairings. The empty-word difference
is zero. [SeaSharp](SeaSharp.lean) proves the same assembly for
a general comparison array with supplied pair bounds. A single
cell of weight one returns the uncut difference. Use
`pattern_integral` for a finite signed sum on common external
cells with different internal line counts. `observe` bounds
any further measurable external pairing of the cells with
coefficients of modulus at most one.
