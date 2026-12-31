# From one vacuum ratio to a moving plane

Let $a\to0$ at fixed side $L=na$. Assume
[`Reference`](ReferenceScale.lean). Thus there is an auxiliary
$M_N\in(0,1]$ eventually, with $1/M_N$ and $Z_{M_N}/Z_0$
each bounded by a fixed power of $1/a$. All growth bounds in
this argument are at a fixed period.

## Ordered polynomials with derivatives

[The weight](RelativeMonomial.lean) $W_m$ sums absolute
coefficients of free words at letter cost $m^{-1/2}$.
It is [subadditive](WeightedSum.lean) and
[submultiplicative](WeightedProduct.lean). If a source $P$
has degree at most $k$ and $0<m\le1$, then
[ordering the contacts](DegreeCost.lean) gives

$$
 W_m(\operatorname{order}P)\le k!\, m^{-k/2}W_1(P).
$$

The bound uses truncations of the free algebra by degree.
A contraction removes two letters. An overestimate by $k!$
is affordable here because the marked fields are fixed before
the cutoff.

The [clover coordinate](Clover.lean) has absolute value at
most two. A color difference costs at most a factor three in
[the uniform norm](ColourNorm.lean). A gluino difference costs
at most three in [the absolute row sum](DifferenceNorm.lean).
Thus for a bare word $w$ of $k$ factors, with $c$ curvature
factors, $h$ total differences and twice-dimension $r$,
[the ordered value at a site](RawWords.lean) costs at most

$$
 k!\,m^{-k/2}a^{-r/2}\,2^c\,3^h .
$$

Sum this estimate against absolute raw coefficients in
[`rawCap`](TermMajorant.lean). The dimension filtration gives a
fixed finite list of words and derivative indices per label.
The [renormalization bound](ProfileGrowth.lean) at exponent one
therefore gives power growth at $m=M_N$. In the site sum
$a^4 n^4=L^4$. With [`NumberData`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/mass_gap_u05_paired_words_20261230/PhysicalHeat.lean)
and [polynomially bounded scalar coefficients](ScalarGrowth.lean),
[`field_power`](FieldPower.lean) gives one exponent $K(V)$ per
label. The bound for a test is $a^{-K(V)}$ times a maximum of a
fixed finite set of sampled derivatives.

## The scalar for exact ordered centering

The [left and right recursions](RightOrder.lean) for pair removal
allow the order of a word to be reversed. The site reflection
matrix satisfies the [charge identity](ContactSpin.lean) with
the sign required by reversing the pair. Hence
[`mirrored_order`](ContactMirror.lean) commutes the full contact
subtraction through the antilinear reversal. Translations
including the antiperiodic signs give [site independence](OneMark.lean)
of the ordered one-mark mean. [Reflection](SiteMirror.lean)
takes it to the conjugate mean for the reflected label.

Use this mean at site zero for each derivative coefficient in
[`exactNumbers`](ExactCoefficients.lean). The resulting scalar is
[exactly the mean of the smeared ordered field](ExactMean.lean).
It has the required transformation law and support.
[The relative bound](ExactGrowth.lean) supplies the power
estimate using the same vacuum ratio. This step applies to the
massless notes, including odd labels whose mean vanishes.

## Why the half-step has arbitrarily high order

Write $v=-a e_\mu/2$ in physical coordinates and
$(T_v f)(x)=f(x-v)$. For a fixed word let $F_N(j)$ be its
normalized ordered reading after translating every test by
$jv$. For each fixed $d$ the profiles of $(T_v-1)^d f$
are bounded by $C_d a^d$ uniformly in the offset. This follows
by [iterating a smooth difference estimate](TestDifference.lean).
The finite family of seminorms can be chosen before taking $d$.

The [product rule](Leibniz.lean) telescopes the ordered product
in its original order, including the scalar terms. Using the
[relative estimate](ReferenceExpectation.lean) gives

$$
 |\Delta^d F_N(j)|\le C_d a^{d-b}.
$$

The exponent $b$ comes from the vacuum ratio and the marked
labels. It is **independent of $d$**. For each fixed $j$, exact
[lattice translation](LatticePeriod.lean) gives $F_N(j+2)=F_N(j)$
eventually. Strict interior support allows the finitely many
translations for each difference. There is no assertion that
all shifts at one cutoff preserve that support. Consequently

$$
 \Delta^{d+1}F_N(j)=(-2)^d\Delta F_N(j)
$$

[eventually at each fixed order and offset](Alternation.lean).
Take $d$ large enough for the requested power.
[`fast_move`](Suppression.lean) bounds the half-step error by
$a^\ell$ eventually for any prescribed integer $\ell$.
[The matrix estimate](FastMatrix.lean) does this for every
entry of a fixed strict family. This removes a separate plane
shift hypothesis from [the chiral reduction](Reduction.lean).
