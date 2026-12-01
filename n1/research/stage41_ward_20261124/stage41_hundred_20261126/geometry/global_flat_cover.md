# A quantitative cover of every compact near-flat Wilson field

## Claim, inputs, and retained scope

Task `stage41-ward-20261124`, Issue #104, Wilson–Majorana B08. Human
operator: Li Botao. Derivation: ChatGPT, GPT-6 Astra Pro, `/root`.
Input main: `aac65b7e7e20d09d761487254c62fb962c06301c`.
This supplies an explicit off-flat action minimum for the fixed-period
weak-coupling program. It does not supply the remaining normal-coordinate
volume bounds, the six normalized Ward remainders, or the interacting
cutoff trajectory.

The relevant prior work is Guo's [noncentral obstruction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6a83c0ae51bc764084a36d3e99eaeb08378e8759/n1/research/shaoyang-verified-evidence-20261126/B08/ward_noncentral_complement.md),
[regular tube](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6a83c0ae51bc764084a36d3e99eaeb08378e8759/n1/research/shaoyang-verified-evidence-20261126/B08/ward_regular_tube_exponent.md),
[flat annuli](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6a83c0ae51bc764084a36d3e99eaeb08378e8759/n1/research/shaoyang-verified-evidence-20261126/B08/ward_flat_annulus_stratification.md),
and [finite-coupling remainder intake](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6a83c0ae51bc764084a36d3e99eaeb08378e8759/n1/research/shaoyang-verified-evidence-20261126/B08/ward_finite_g_remainder.md).
In particular a strictly positive action minimum outside only the sixteen
central charts is false. The cover below includes every commuting
holonomy, with no omission of noncentral flats.

Retain the full periodic four-dimensional SU(2) link field on side N,
N >= 2, and the original action

$$
 S_W(U)=2\sum_p(2-\operatorname{tr}_{\mathbf2}U_p)
       =2\sum_p\|I-U_p\|_{\mathrm{op}}^2.
 \tag{1}
$$

One positively oriented plaquette per coordinate pair is summed. The norm
is the fundamental operator norm. Gauge transformations are periodic site
transformations and are the identity at the chosen root. They preserve
the original thermal Majorana boundary condition. No source or fermion
coordinate is removed.

For every U there is such a gauge transformation and a flat field for
which the maximum link distance is at most

$$
 \sqrt{3N(N-1)}\left(\frac{S_W(U)}2\right)^{1/2}
 +\sqrt N\left(\frac{S_W(U)}2\right)^{1/4}.
 \tag{2}
$$

Consequently, for 0 < epsilon <= 1, if no rooted gauge transform of U
lies at maximum link distance less than epsilon from a flat field, then

$$
 S_W(U)>\frac{\epsilon^4}{8N^2}.
 \tag{3}
$$

We give an explicit finite cover of the complete flat family in Section 4
and obtain a bound on every original signed source minor outside that
cover in Section 5. The cover consists of full link neighborhoods modulo
rooted gauge. It is not a normal-coordinate Haar atlas.

## 1. Rooted paths and the full plaquette budget

Identify sites with coordinates from 0 through N-1. Let P_x be parallel
transport along the path from the root to x, taking directions 1, 2, 3,
4 in that order. This family is the path family of a spanning tree.
Use the exact link transform

$$
 V_\mu(x)=P_x U_\mu(x)P_{x+\hat\mu}^{-1},
 \tag{4}
$$

where the endpoint is reduced modulo N. Let H_mu be the full direction-mu
cycle holonomy at the root. This H_mu is independent of any gauge fixing
of the other links. Define the seam field from these four matrices:
its direction-mu link is I for x_mu < N-1 and H_mu for x_mu = N-1.
The seam field need not yet be flat.

Interchanging two adjacent perpendicular steps changes a path transport
by a conjugate of one elementary plaquette. For a sequence of interchanges,
unitary telescoping gives the sum of the individual plaquette distances.
Cauchy--Schwarz gives the square root of the number of used plaquettes
times their squared-distance sum. This argument uses fundamental links
and their exact products.

For a nonseam link, move its last direction-mu step left through the
later-direction part of P_x. Exactly

$$
 \sum_{\nu>\mu}x_\nu
 \tag{5}
$$

distinct elementary plaquettes suffice. For a seam link, first make those
interchanges, then move the resulting full direction-mu cycle left
through the earlier-direction path. The total is

$$
 N\sum_{\nu<\mu}x_\nu+\sum_{\nu>\mu}x_\nu
 \le 3N(N-1).
 \tag{6}
$$

Each earlier rectangle has one transverse direction nu < mu and contains
N x_nu plaquettes; each later strip has nu > mu and contains x_nu.
Different rectangles have different orientations. Within each rectangle
the transverse range is shorter than N, so no plaquette repeats on the
torus. These facts justify using the single action sum (1), rather than
silently charging it several times. The result is the uniform bound

$$
 \max_{x,\mu}\|V_\mu(x)-
          (\hbox{seam field from }H)_\mu(x)\|_{\mathrm{op}}
 \le\sqrt{3N(N-1)}\left(S_W(U)/2\right)^{1/2}.
 \tag{7}
$$

The same interchange proof compares the root cycle words H_mu H_nu and
H_nu H_mu. The N by N coordinate rectangle contains exactly N^2 distinct
plaquettes, including the periodic seam plaquettes. Hence

$$
 \|H_\mu H_\nu-H_\nu H_\mu\|_{\mathrm{op}}
 \le N\left(S_W(U)/2\right)^{1/2}.
 \tag{8}
$$

No small-field chart, action expansion, or flux-sector deletion was used.

## 2. Four almost-commuting SU(2) matrices

Here is the needed finite group lemma. If four SU(2) matrices have all
pairwise commutators of operator norm at most eta, they admit four
commuting SU(2) matrices at individual operator distance at most sqrt(eta).
For eta >= 2, take the nearest central signs: every SU(2) matrix is within
sqrt(2) of one of the signs. For eta = 0 the original matrices suffice.
It remains to prove the assertion for 0 < eta < 2.

For an SU(2) matrix write r for the operator norm of its traceless part.
Thus r is the absolute sine of its eigenangle. Let r be largest among
the four matrices. If r <= sqrt(eta/2), replace each matrix by its nearest
central sign. Its exact squared distance to that sign is

$$
 2-2\sqrt{1-r_\nu^2}\le 2r_\nu^2\le\eta.
 \tag{9}
$$

Otherwise choose the common circle subgroup centralizing a matrix that
attains r. For another matrix H, let s be the length of its imaginary
quaternion part perpendicular to this circle's axis. The exact SU(2)
identities, or multiplication of unit imaginary quaternions, give

$$
 \|[H_{\rm max},H]\|_{\mathrm{op}}=2rs,
 \qquad
 \min_{K\text{ in the circle}}\|H-K\|_{\mathrm{op}}^2
       =2-2\sqrt{1-s^2}\le2s^2.
 \tag{10}
$$

The distance formula follows by maximizing the Euclidean inner product
of the unit quaternion H with the unit circle: the maximal inner product
is sqrt(1-s^2), and squared chord distance is twice one minus that inner
product. It selects an actual SU(2) matrix on the circle, not a restricted
physical field sector. Since s <= eta/(2r), every distance is at most
eta/(sqrt(2)r) < sqrt(eta). All selected matrices commute, proving the
lemma for any finite family, in particular for all four holonomies.

Apply this lemma to (8). Replacing the four seam holonomies by their
commuting choices changes each seam link by at most
sqrt(N)(S_W/2)^(1/4). The new seam field is exactly flat, including all
intersections of seams. Combining with (7) proves (2).

## 3. Exact action threshold

Suppose S_W <= epsilon^4/(8N^2). The two terms of (2) then obey

$$
 \sqrt N(S_W/2)^{1/4}\le\epsilon/2,
 \qquad
 \sqrt{3N(N-1)}(S_W/2)^{1/2}
 \le\frac{\sqrt{3(N-1)/N}}4\epsilon^2
 <\epsilon/2
 \tag{11}
$$

for 0 < epsilon <= 1. This proves (3), including its strict sign.
At N = 42 its denominator is exactly 8 N^2 = 14112.

The central commuting stratum explains the square root in the group
lemma: for two
unit-quaternion matrices with the same imaginary length r along
orthogonal axes, the commutator norm equals 2 r^2. For any common circle,
at least one of the two imaginary vectors has perpendicular length at
least r/sqrt(2); its distance to that circle is at least r/sqrt(2).
Thus the square-root dependence on the commutator cannot be replaced by
a uniform linear dependence near central pairs.

The fourth-root field estimate also has the correct power at each fixed
N. Take constant links exp(t J_1) and exp(t J_2) in directions 1 and 2,
identity in the other directions, with unit imaginary quaternion axes
J_1 and J_2 orthogonal and 0 < t <= pi/(2N). Direct multiplication gives
S_W = 8N^4 sin^4(t). The two root cycle holonomies have orthogonal
imaginary parts of length sin(Nt). Every flat comparison field has
commuting cycle holonomies; if all link differences are at most delta,
their cycle differences are at most N delta by unitary telescoping.
The preceding lower bound therefore gives

$$
 \delta\ge\frac{\sin(Nt)}{\sqrt2 N}
 \ge\frac{\sqrt2\,t}{\pi}
 \ge\frac{S_W^{1/4}}{2^{1/4}\pi N}.
 \tag{11a}
$$

These are exact inequalities on the stated interval. A uniform higher
power of S_W cannot bound the distance near these central fields.
The proof does not assume a noncentral normal gap at the central strata.

## 4. Finite full-flat cover with an explicit cardinality

Every commuting quadruple in SU(2) lies in one common circle, including
quadruples of central signs. It is therefore specified by a unit axis
and four circle angles. To obtain an explicit axis net, take every
nonzero integer vector in the cube with coordinate bounds
ceil(8/epsilon), and normalize each vector to length one. For any unit
axis, rounding ceil(8/epsilon) times that axis to the nearest integer
vector gives an error at most sqrt(3)/2. The rounded vector is nonzero.
After normalization the axis error is at most
sqrt(3)/ceil(8/epsilon) < epsilon/4. There are at most
(2 ceil(8/epsilon)+1)^3-1 such axis choices. No coordinate chart at a
singular flat is assumed.

Take an equally spaced angular grid of size ceil(16/epsilon) in each
circle. Because pi < 4, the nearest angular distance is strictly less
than epsilon/4. Changing axis costs at most its Euclidean distance;
changing angle costs at most its angular distance. Thus this construction
gives at most

$$
 \big[(2\lceil8/\epsilon\rceil+1)^3-1\big]
 \lceil16/\epsilon\rceil^4
 \tag{12}
$$

flat seam representatives, such that every flat seam representative is
within epsilon/2 in the maximum link norm of one of them. Take the
union of their rooted-gauge-saturated open link balls of radius epsilon.
By (11) used with epsilon/2, this union contains every configuration with

$$
 S_W(U)\le\frac{\epsilon^4}{128N^2}.
 \tag{13}
$$

This is a finite quantified covering statement for the whole low-action
region. It includes both central and regular flat anchors. Its complement
has the strict action floor epsilon^4/(128N^2). For N = 42 and
epsilon = 1/10^12 the floor is exactly

$$
 \frac1{225792\cdot10^{48}},
 \tag{14}
$$

and the number of representatives is at most
[(16*10^12+1)^3-1] (16*10^12)^4. This epsilon is a full-flat link-distance
radius; it is not identified with Guo's central Lie-coordinate radius.

The bound counts representatives, not a normal atlas with volume
Jacobian. It supplies no Gaussian power for an individual neighborhood.
To combine with Guo's regular and central coordinates one must still
prove that their quantified images cover an admitted neighborhood of
this complete flat set, and bound their densities and all overlaps.

## 5. Original signed source and mass-derivative tails

The following application uses the full physical compact measure before
division by its signed vacuum. Keep the original thermal Wilson matrix
D_W(m;U), charge-conjugation matrix C, and oriented Majorana measure.
There are 12N^4 original Majorana coordinates. On |m| <= 1/2592, and
also on every complex mass circle of radius 1/2 centered in that cap,

$$
 \|C D_W(m;U)\|\le\|D_W(m;U)\|
 \le |m+4|+4<9.
 \tag{15}
$$

C is unitary in the inherited convention. In each direction the two
Wilson spin factors have orthogonal ranges and commute with the
unitary covariant shift, so the paired hopping norm is one. Summing the
four directions proves (15) for every compact field and seam.

An original source coefficient with an even set I of occupied Majorana
coordinates is the oriented Pfaffian of the complementary principal
matrix. By the determinant identity and the operator-norm bound its
absolute value is at most 9^(6N^4-|I|/2), including complete saturation.
Odd coefficients vanish identically. For a gauge-dependent scalar
coefficient F(U) with finite supremum norm, the unnormalized original
coefficient integrated over the complement of the cover in Section 4
satisfies, for every integer k >= 0,

$$
 \left|\partial_m^k\int_{\rm complement}
 F(U)\operatorname{Pf}\big((C D_W(m;U))_{I^c,I^c}\big)
 e^{-S_W(U)/g^2}\,dU\right|
 \le k!\,2^k\|F\|_\infty
 9^{6N^4-|I|/2}
 \exp\!\left[-\frac{\epsilon^4}{128N^2g^2}\right].
 \tag{16}
$$

The normalized product Haar measure of any subset is at most one.
For k = 0, (16) follows directly from (13)--(15). For k > 0,
the coefficient is an entire polynomial in m; Cauchy's formula on the
radius-1/2 circle gives k! 2^k. The set of integration is independent of
m, so the same circle estimate applies to the integral itself. This
argument never divides by a background Pfaffian and therefore retains
singular backgrounds and all saturation strata. Apply it coefficient by
coefficient and sum the actual gauge weights for any of the original
six clover-current channels and their mass derivatives; no current is
replaced and no contact term is discarded.

Equation (16) is an absolute unnormalized tail estimate. To obtain a
vacuum-relative Ward error one must still divide by the actual signed
vacuum and include the central, regular-flat and cone-core contributions.
The large factors in (16) have not been claimed uniform in N. This is the
first off-flat supplier, not a named positive-coupling Ward interval or
a proof of B08.

## Verification and next estimate

`verify_flat_cover.py` checks the path-strip and cycle-rectangle counts,
the exact rational action and rooted-link inequalities on nonabelian
periodic fields, the SU(2) commuting-circle inequalities, and the exact
thresholds. It does not numerically integrate the physical measure.
The analytic proof supplies the all-N result; finite checks are separate.

The next missing estimate is a quantitative normal-coordinate covering
and its full Haar/minor/action constants on the same complete near-flat
region, followed by the signed relative six-channel budget. The
cutoff-uniform interacting trajectory remains a further obligation.
