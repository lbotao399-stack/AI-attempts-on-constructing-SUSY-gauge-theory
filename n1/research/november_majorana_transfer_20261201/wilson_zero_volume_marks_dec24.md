# The marked sources after the thermal volume limit

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14.2, C18, D01.2, D02.2, D04.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [series §1](wilson_zero_volume_series_dec24.md),
[hierarchy (1)–(4)](wilson_zero_volume_hierarchy_dec24.md),
[infinite §§1–3](wilson_zero_volume_infinite_dec24.md)
and [intervals (1)–(4)](wilson_zero_volume_intervals_dec24.md)
through **54ff74de3d4bcecd98461b7dce62cce6b8c870a4**.

## 1. A single subsequence for all the local sources

At fixed spacing use any subsequence and link limit $\mathbb P$
of infinite §1. Let $V_0$ be any finite stack of ordinary rows
$v_i^T$ on a fixed finite set of sites, with bounded local
Borel dependence on the links. In the source order of
[bands (1)](wilson_clover_bands_dec23.md) the divided skew
two-form on singular marks is
$$
             -a V_0\mathbf1_{ds}(|D|)G C^{-1} V_0^T .               \tag{1}
$$
The notation $\mathbf1_{ds}$ means spectral measure.
All matrix elements are finite complex measures on the
common compact singular interval by the spectral theorem,
since $G C^{-1}V_0^T$ has square-summable columns. They
are skew almost surely. Indeed test against polynomials
with rational coefficients. Each finite-volume matrix is
skew by the paired form in bands §1. The same holds in
the joint law limit by infinite §1, hence for the measures
by density. Equivalently perform this check on the countable
coordinate vectors before choosing the rows.

Take the Pfaffian expansion on every even sublist, multiplying
the entries of (1) by product of measures on separate marks
and then forgetting their order. Multiply the resulting
ordinary series by the mixed exponential in series §1 and
the scalar exponential in hierarchy §1. This defines the
divided coefficients on the infinite link law.
To check that these are the original list measures in finite
volume, replace $\mathbf1_{ds}$ by a test $h(s)$ in (1).
In the skew basis the pair $j$ now contributes $h(s_j)J/s_j$
with the original factors of $a$ and the two columns.
Expansion selects disjoint pairs with precisely the multiplier
$\prod_{j\in I\ {\rm pairs}}h(s_j)$ in bands (1) divided by
$p$. Polarization gives all symmetrized products of tests.
These determine the list measures by uniform polynomial
approximation on the compact product and symmetrization.

Consequently at every fixed degree all integrated coefficients
converge on continuous tests of the lists, including products
with any fixed bounded local Borel observables. In detail,
first use product tests and infinite §1. The variations
at a fixed degree have bounded moments of every fixed order
for sufficiently large volumes. Indeed the variation of
each entry of (1) is at most $a$ times the product of the
two norms of the vectors on either side of the spectral
measure, by orthogonality and Cauchy–Schwarz. Apply spectrum
(2) with $q=2$ to the finite support. This permits the uniform
approximation just used, also in joint law on the measures
with their weak topology. For example use a countable dense
list of continuous tests, with tightness on balls of bounded
variation by the moment estimate. The same argument gives
joint convergence with the bounded Borel row entries and
local multipliers by Haar approximation in infinite §1.

For a fixed finite number of sharp bands, the coefficients
also converge after grouping by bands, uniformly in their
endpoints. Use intervals §2 on the products in the Pfaffian.
One can weight every mark by $\max(1,s^{1-q})$ for
$1\le q\le4$ also in this assertion. First cut the weights
continuously at a fixed positive distance from zero. The
remainder of each entry has variation bounded, up to the
fixed row factors and $a$, by
$$
         \left\| |D|^{1-q}
            \mathbf1_{[0,2\delta]}(|D|)G C^{-1}v_i\right\| .
$$
For $\delta<1/2$ bound the square by the corresponding
inverse $2q$ trace on the finite support times the squared
row norm, using $G=A^{-1}\gamma_5$ and $|D|=|A|$.
Spectrum (1) and infinite (1) make the upper limit of its
moments tend to zero as $\delta$ decreases. This uses only
fixed orders as volume increases. No inverse powers at an
atom at zero are needed.

## 2. Uniform variation in the spacing limit

All **bounds** in series (1) and hierarchy (1) for fixed
allowed lists pass to these infinite coefficients, replacing
the undivided integral over $Z_1$ by expectation of the
divided measures under $\mathbb P$. For the condition that
some mark be below the threshold use half the stated $b_1$.
Indeed on a finite set of coefficients truncate each extra
weight continuously by a finite cap. Total variation is a
supremum over continuous tests of supremum norm at most one
on the compact space of unordered lists, and is lower
semicontinuous for the weak topology. For the low part take
a continuous multiplier between zero and one equal to one
when a mark is at most $b_1/(2\beta)$ and supported where
a mark is at most $b_1/\beta$. Include the empty-list
target, a bounded local function through $W$, in the joint
convergence above. Pass by the lower bound on expectations
of nonnegative lower semicontinuous functions and remove the
caps, then exhaust the lists. At fixed spacing every row,
path and scalar used in hierarchy §1 is local and bounded
even if its bounds grow as spacing decreases. The estimates
used before passage were uniform in the side. The same
argument for finite maxima over deterministic row arrays,
then countable dense exhaustion at fixed support, gives the
supremum bounds in series (1), now allowing arbitrary
measurable choices of the supported arrays in the infinite
law. The coefficients depend continuously in variation on
any fixed finite stack of such arrays on the full set of
infinite §2.

The total variation estimate for the vacuum graph in mixed
(2) passes by testing its compact product against continuous
functions. Push forward the infinite coefficients and apply
hierarchy §1. Thus (2)–(4) of hierarchy hold also with the
volume taken first at each spacing, **independently of the
choice of the thermal link subsequence at that spacing**.
All degree tails have the same estimate from twice the radius.
This conclusion concerns the subsequent spacing limit.
At fixed spacing the first passage on ungrouped marks is weak.
In particular there is no assertion of variation convergence
from discrete spectral lists to a diffuse law at that step.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
