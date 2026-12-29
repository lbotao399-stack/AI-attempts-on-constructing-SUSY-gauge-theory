# Application on the common residual trajectory

[Issue 305 and input](README.md). Li Botao, operator.
OpenAI Codex GPT-6 `/root`, author, 29 December 2026 UTC.

## 1. Which estimate goes into the finite theorem

Keep [the finite definitions](finite.md). Use [Start §§1–3](../../mass_gap_d01_vanishing_sea_mass_20261229/start.md),
including its cited adjoint estimates, selected zero-mass uncut hierarchy
and [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16, 48 and 118–127, PDF blob `693327be07b624cd7c98344da10f6c6bab533fbb`.
The following application is conditional on those inputs and the
named physical estimates. The new finite theorem uses the actual
residual stage. No valence inverse is added to the massless sea.

Fix the plateau, observing level $s$, selected period $d$ and data
class of Start. At depth $N$ keep its ratio $L$ and exponent $\theta$,

$$
 a=a_s L^{s-N},\qquad u=\lceil N^\theta\rceil,\qquad
 v=\lceil\sqrt u\rceil,\qquad \rho=L^{-v},\qquad m=a\rho.
 \tag{1}
$$

Keep the running reference gauge coefficient unchanged on switching
on $m$, [Trajectory](../../mass_gap_d01_common_residual_trajectory_20261229/trajectory.md),
the common smooth Ward profile and the
[accepted Taylor prescription](../../mass_gap_d01_common_residual_trajectory_20261229/D01_COMMON_SCOPE_RECEIPT.md).
Mass is a source in local Taylor subtraction. The numerical
subtractions that depend on mass must be evaluated there. See also
[the review addendum](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1628#issuecomment-8190664690).

As in Start, $P_N$ denotes a bound by a fixed polynomial in $1+N$
and may change between estimates. Use the original $B=B_{s,N}$,
comparison $T$ and $F=B-T$ of [Columns (1)](../../mass_gap_d01_vanishing_sea_mass_20261229/columns.md),
and the prescribed measured rows $g$ of [Paths (1)](../../mass_gap_d01_vanishing_sea_mass_20261229/paths.md).
Replace $B$ by $T$ and $g$ by zero **only on chosen ordinary spectral ends**.
The comparison is evaluated on the same draw.

For the first chiral coordinate $l$ of an output line, take $f=lF$
or a prescribed chiral measured row $f=g$. By [Source §§2–3](../../mass_gap_d01_vanishing_sea_mass_20261229/source.md),
$P_m(f)=p_m m\|fK_m\|^2$ and $P_m(f)\le P_{m,s}(f)$.
Thus the input to [Finite (7)](finite.md) follows from the
**one-row** estimates, with no absolute product moment,

$$
 \begin{aligned}
 m\mathbb E_m\|lFK_m\|^2&\le P_N L^{-u/4},&
 m\mathbb E_m\|gK_m\|^2&\le P_N a^{4/5},\\
 R&\le\sqrt a\,P_N,&
 M^2&\le P_N\left(a+\frac{L^{-u/4}+a^{4/5}}{a\rho}\right).
 \end{aligned} \tag{2}
$$

Here $R,M$ are admissible upper bounds as in Finite §3. Choose $M$
positive. The last inequality uses [Finite (5)](finite.md) and
`integrated_center`. The deterministic estimate on the comparison
row is part of Columns (1). The two chiralities and the other spin
coordinate obey the same estimate by the paired-row convention.
For fixed bounded combinations, expand in the fixed output basis
and apply Cauchy–Schwarz in that finite list. For $g$ take the full
transport and root weights in Paths **before** allowing an additional
bounded multiplier.

For $r$ ordinary pairs the substitution gives

$$
 \frac{2R^2}{m}\le \frac{P_N}{\rho},\qquad
 2RM\le P_N\left(a+\rho^{-1/2}(L^{-u/8}+a^{2/5})\right).
 \tag{3}
$$

For a raw marked unit use `raw_centered`. For a centered leg
remove the unit. Each of its two prices is at most $R^2$ by
`unit_price`. A separate unmarked unit remains once in the
nonspectral coefficient. Thus at fixed degree, including the
bounded absolute physical multipliers below, (7) of Finite gives

$$
 \left[\sum_{\substack{b\\\mathrm{joint\ cells}}}
            |Y(b)-\widetilde Y(b)|\right]_m
 \le P_N\rho^{-r}(L^{-u/8}+a^{2/5}) .
 \tag{4}
$$

For the centered case use `total_variation` with the adjusted
prices above. For different internal counts take the maximum
ordinary count for $r$ and sum the finite costs. By Start (2),
(4) decays faster than every fixed inverse power of $1+N$.
The proof bounds the entire independent tuple sum. This deals
with subdivisions **inside** the low region, both sides of a
cutoff, and simultaneous high subdivisions.

At finite dimension, measurability in these formulas has a
direct realization. Order the eigenvalues of $D^*D$ with repetitions.
They are continuous in the matrix entries by the min–max formula.
Each equality pattern of the ordered list is Borel. On that stratum
the projector is the finite product of
$(D^*D-b^2)/(c^2-b^2)$ over the other distinct heights $b$.
This agrees with the whole projector in Finite (3). It makes each
price and each variation with Borel masks and finite cell tests
measurable. For a Borel label space the same argument uses the
finite equality pattern of the labels on the finite tuple set.
Use zero extensions off the admitted histories for estimates there.
Counting bounds and $m>0$ give integrability for each fixed cutoff.
The prescribed auxiliary draws are probability kernels over product
Haar, giving the required pushforward before weighting. These
measurability and kernel constructions are analytic steps.

## 2. Absolute opposite-Weyl variation in a smaller window

There is a separate bound on the **value** of an opposite pair.
For opposite chiralities of $f,h$, compare the projected rows
$fE_c,hE_c$. The charge commutes with $\Gamma$, and $E_c$
preserves chirality, so the unit between these rows is zero.
On this height the inverse equals $D_m^*/d_c^2$. Hence

$$
 \begin{aligned}
 d_c^2 |fE_cD_m^{-1}C^{-1}h^T|
   &=(1-m)|fE_cD^*C^{-1}(hE_c)^T|\\
   &\le(1-m)c\|fE_c\|\|hE_c\|,\\
 \|fE_c\|&=d_c\|fD_m^{-1}E_c\|.
 \end{aligned}
 \tag{5}
$$

The second line uses $\|fE_cD^*\|^2=c^2\|fE_c\|^2$.
Divide by $d_c^2>0$ and apply Parseval on the two inverse rows.
[SeaOpposite](SeaOpposite.lean) proves for every $q\ge0$,

$$
 \sum_{\substack{0\le c\le q\\\mathrm{distinct\ heights}}}
 |fE_cD_m^{-1}C^{-1}h^T|
 \le (1-m)q\|fD_m^{-1}\|\|hD_m^{-1}\| .
 \tag{6}
$$

This includes $c=0$ even for an admitted singular massless matrix.
The reverse order follows by `bin_skew`. If each integrated squared
inverse norm is at most $P/a$, then for a physical width $\kappa\ge0$
[SeaMoment](SeaMoment.lean) proves

$$
 \mathbb E_m\sum_{\substack{0\le c\le a\kappa\\\mathrm{distinct\ heights}}}
 |fE_cD_m^{-1}C^{-1}h^T|
 \le (1-m)\kappa P .
 \tag{7}
$$

The same upper bound applies to the subset $d_c\le a\kappa$ since
$d_c\ge c$ on the true spectrum. For $\kappa<\rho$ the latter
subset is empty. The original-height version of (7) still applies.

For $f=lB$ the paired row is the other output coordinate up to its
sign. This follows from the real, spin-blind column in
[Retained §1](../overlap_division_retained_dec24.md),
blob `59e21bc5fe4d4585840a014a9160bcfbcc16b8d2`. For the
increasing schedule, [Variation §4](../overlap_joint_schedule_variation_dec26.md),
blob `12bdbf486f0432f8c14c37b4f4e2107536bf0b27`, lines 358–365,
keeps this intertwining under composition, real wave factors and
the original seam signs.
Read the corresponding signed two-slot **centered** component
of the unscaled retained vector. At zero mass it is zero pointwise
by [Chirality (1)](../../mass_gap_d01_common_residual_trajectory_20261229/chirality.md)
with the cited index input, since the excess is $2$ or $-2$ and
the index is in $4\mathbb Z$. At positive mass this component
equals $P_m(f)\ge0$. The coordinate functional is fixed at $s$,
so [Analytic (5)](../../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md)
bounds the normalized integral of that coordinate. Specifically,

$$
 0\le m\mathbb E_m\|fK_m\|^2=[P_m(f)]_m\le P_N\rho,\qquad
 \mathbb E_m\|fD_m^{-1}\|^2\le P_N(a+1/a)\le P_N/a.
 \tag{8}
$$

The final polynomial may increase. This use of positivity is
essential. Taking absolute values of an arbitrary signed fine
component after pushforward would not justify (8). Apply (2) to
$F,g$ and use $T=B-F$. By Start (2),
$(L^{-u/4}+a^{4/5})/\rho$ tends to zero. Thus (7) holds with
$P=P_N$ for the ordinary rows above.

For a specified matching with $r\ge1$ ordinary pairs, require
one opposite pair in $c\le a\kappa$ and allow **any** joint
mask of modulus at most one on all the heights. For each other
line sum its absolute values on the same draw using (3). Equation
(7) gives $P_N\kappa\rho^{-(r-1)}$ including polynomial multipliers.
A finite union over marked lines costs at most $r$. In particular
take $\kappa=L^{-\lceil u^{3/4}\rceil}$. Then

$$
 \log\big((1+N)^M\kappa\rho^{-(r-1)}\big)
 =M\log(1+N)-\log L\,
 \big(\lceil u^{3/4}\rceil-(r-1)\lceil\sqrt u\rceil\big)
 \longrightarrow-\infty
 \tag{9}
$$

for every fixed polynomial exponent $M$ and fixed $r$. This is
a statement on an inner opposite line. Same-chirality saturated
words, including their kernel terms, remain present.

## 3. Contacts and limits

Use [Cuts §§1–3](../overlap_window_contacts_dec28.md) and
[Sharp §§1–3](../../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md)
on each physical list. Each matching of incident equation terms
deletes its occupied positions with the original permutation sign.
Keep the full incident action, including $F_{\rm eq} C^{-1} B^T$,
the common births, coincidence terms and the fixed delayed
operator expansion on both sides. Equation (2) of Finite gives
the bare incident power. The polynomial absolute costs for the
other fixed contact factors and the fixed-level physical operators
are those in Paths §§2–3 and Sharp §3. The left-source sign for $p$
odd slots is $(-1)^{p(p-1)/2}$ exactly once. Put the resulting
patterns on common external bins before assembly. This is the use
of `pattern_integral` in (4). The new Lean proof does not implement
the full renormalization of these operators.

For the grouped low **value**, a prescribed nonempty matching of
$j$ high pairs has bound
$C_{b,H}(1+N)^{-j\delta}$ plus the rapid error of Sharp (5)
at its allowed physical threshold $b$ and weight bound $H$.
That theorem keeps the entire uncut complement until after the
marked high pairs have been estimated. Expand the remaining low
choices by the same finite high subtractions. One obtains the
integrated absolute high remainder of Sharp §2. Thus for the
grouped low reading its difference from the uncut reading is the
negative of this high remainder. The additional comparison error
is bounded by (4). [SeaLimit](SeaLimit.lean) proves the integral
identity and the two limit transfers. In particular if the uncut
limit is nonzero the grouped low and its comparison have that
same nonzero limit. No smallness of the total absolute low value
is used.

Apply [Selection §3](../../mass_gap_d01_vanishing_sea_mass_20261229/selection.md)
and [Limits §§1–2](../../mass_gap_d01_common_residual_trajectory_20261229/limits.md)
to the combined estimates. For each finite stage of the diagonal
take the largest of the finitely many onsets, including (9)
where used. Equation (4) needs no enumeration of the partitions.
The high **value** estimates retain their stated threshold
restrictions. The unfiltered measured comparison uses Selection
(1) at the common delayed start and the
[physical incidences](../../mass_gap_d01_common_residual_trajectory_20261229/incidences.md).
Take the cutoff limit at each selected period, then the local
period limit. No fine absolute comparison between sea masses
or arbitrary moving-threshold high estimate follows.
