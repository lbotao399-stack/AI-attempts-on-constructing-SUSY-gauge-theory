# The complete mixed tensor experiment on the physical Wilson cube

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, C18, D01, D02, D04, D06, D07 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the common mass and tests](wilson_clover_target_dec23.md),
[mixed (1)](wilson_clover_mixed_dec23.md) and
[bands (4)](wilson_clover_bands_dec23.md) through
**9401bee4012ef8e65d398cc562121c0ec018e8b2**.

## 1. One entire functional

With the norm, markers and original signed exponent of
bands §2, at fixed exterior radius sum at most $R$,
$$
 \boxed{\displaystyle
    \frac1{Z_1}\int\|Z-p\,e^{-\xi^T M^*\zeta}\|_{r,\mathrm{var}}
       \,d\mu_{\rm g}\le C_R\beta^{-1/60}.}                          \tag{1}
$$
Indeed the surplus costs $C_R a/d$. On the event used
in mixed §1 the two mixed exponentials have uniformly
bounded arguments in the absolute sum norm. Telescoping
therefore bounds the norm of their difference by
$C_R\sum_{i,j\ {\rm tag\ pairs}}r_i r_j|M_{ij}-M_{ij}^*|$.
Use mixed (1) with $|p|$ after taking this bound.
On the complement use the mixed determinant bound
$\exp(C_R\sqrt\beta)$ in bands §2 and mixed (2).
This proves (1) also for countable lists by exhaustion.
Tails beyond degree $k$ have the additional bound
$C_R2^{-k}$ by applying the estimates at twice the radius.
Here the choice of the transport for each source is fixed
before the integral in (1).

For observations on a finite polygonal graph, push these
coefficients forward to the fundamental edge products.
The error in (1) bounds the total variation error on the
graph. The signed vacuum there converges in total variation
to product probability Haar $dW$ by [radial series (2)](wilson_radial_series_dec23.md)
with the same period check as in mixed §3. We thus obtain
in field order, for $k$ equation tags first and $l$ ordinary
tags, zero unless $k=l$, and otherwise
$$
     \boxed{\displaystyle
          (-1)^{k(k-1)/2}\det [M^*_{i,k+j}]_{1\le i,j\le k}\,dW .}   \tag{2}
$$
Here the factor $(-1)^k$ from moving $2k$ left tags to
field order cancels the minus per source pair. The empty
matrix gives one. This uses one product on a shared interval,
and its inverse on reversal. Subdivision follows by exact
composition and Haar convolution. Gauge-invariant sums on
common anchor colors follow by the finite contractions.
The original signed mass is present in all integrated
coefficients of (1).

At degree $b'=k+l$ the error in (2) tested by a compact
joint profile $\Phi$ is bounded in variation by
$$
                   C_{b'}\beta^{-1/60}
                              \|\Phi\|_{C^{6b'+2}} .
$$
The determinant on a joint profile identifies each pair of
positions and integrates its common variable in four
dimensions. Expand $\Phi$ in a periodic box with a slightly
larger lift and smooth product cutoffs equal to one on
its support. At maximal frequency $J'$ the restored product
of first-derivative norms costs at most $C_{b'}(1+J')^{b'}$.
For $b'>0$ the number of modes is at most
$C_{b'}(1+J')^{4b'-1}$. Integration by parts gains
$(1+J')^{-6b'-2}$, giving a summable power $-b'-3$.
Thus the same functional works on the smooth completions
of countable test lists for each fixed geometry, on every
source sublist and every fixed degree. Normalization,
graded permutation, multilinearity, conjugation of readings
and the common mixed contacts follow directly from (2).

## 2. Physical volume and rotations

For fixed compact supports and graph the proof applies
at each sufficiently large fixed physical side $3^{i-j}$
and uniformly up to $i\le C_0j$. Hence taking the spacing
limit first on these cubes and then increasing the
physical side gives the same result as every joint limit
with $i-j\to\infty$ in this range. At fixed $j$ the
mass and coupling may be held common over the compared
sides by using $\beta=4\log(1/a)$. This gives no
volume-first theorem at negative mass.

In four-space a proper rotation acts on the increasing
planes by its orthogonal action on two-forms, on each
spinor by the spin lift $S$, and on the graph, anchors
and test positions by the actual rotation. On both
arrays in [planes (1)](wilson_clover_planes_dec23.md)
the plane metric is preserved. In particular a rotation
mixing a time plane with a spatial plane preserves the
same two by two matrix $G$ with no extra angular factor.
For spin, $S C^{-1}S^T=C^{-1}$ by the Clifford charge
identity in [radial limits §3](wilson_radial_limits_dec23.md).
The equal-anchor relation, common pair diagonals and Haar
subdivisions are unchanged. This proves translation and
continuous spin covariance including the two-form action
in (2). The off-diagonal type entry is retained. There
is no need to select a preferred time direction in it.
The finite ray paths for the rotated experiment are
constructed afresh. As in the cited §3 this is covariance
with external geometric labels. It asserts no continuity
of the probability norm of an unsmeared moving polygon.

## 3. Positive time

Use any finite family of words, all their supports, anchors
and observed segments in a compact positive region with a
fixed distance from the time reflection plane and the
opposite seam. Reflect by the antilinear order reversal
$\Theta$ of [radial reflection (1)](wilson_radial_reflection_dec23.md),
blob **a77e951fd50afc66d2617edd823f9807267e73b3**.
Each positive representative has actual positive support
for small $a$. A clover has time radius at most one.
Time reversal permutes its leaves and reverses the
orientation of exactly the electric planes. Thus $Y$
is multiplied on the right by the diagonal plane signs,
and $P$ obeys exactly the same rule even on deficient
rank. Every reversed path is reflected with all its uses.
For the union of two halves the position estimates of
mixed §3 apply separately on each half. Across the two
halves no mixed pair is possible, and the graph uses
disjoint representatives. Bands (4) includes arbitrary
link-dependent rows in both halves.

There is no equation self-contraction across the plane
by range one. The charge identity
$(-C\gamma_0) C^{-1}(-C\gamma_0)^T=-\overline{C^{-1}}$
supplies a minus canceled by reversal of each skew pair.
The two electric signs cancel on every nonzero
electric pairing. With $s(F)$ the limiting reading of
one word, the Pfaffian of the ordered diagonal blocks
and the disjoint graph integrals therefore give
$$
        \boxed{\displaystyle
          \lim \langle(\Theta F_i)F_j\rangle
                    =\overline{s(F_i)}s(F_j).}                       \tag{3}
$$
For fixed words the lower bound on the real part of
the quadratic form at finite cutoff is
$-C\beta^{-1/60}(\sum_{i\ {\rm words}}|c_i|)^2$ by
§1, where $c_i$ are the coefficients of the combination.
This includes arbitrary smooth joint tests on each side,
odd words and internal contacts. The limiting quotient
has dimension one on inclusion of the empty word.
It supplies no positive-energy excitation.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
