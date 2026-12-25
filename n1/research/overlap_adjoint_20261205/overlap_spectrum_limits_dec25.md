# A single distributional limit at the fitted target on every fixed torus

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2, D02.2 and D04.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [the rounded joint comparison (1)](overlap_spectrum_angles_dec25.md)
through **131f3b90b0f6f1b4845e874d76d2aeb2dafa00b9**,
[continuation (2)–(4)](overlap_division_continuation_dec25.md),
blob **bd2785fc5830c219a381d9bb9764159d89393331**,
[scalar (3)–(7)](overlap_division_scalar_dec24.md),
blob **ada8435b94c8e452577f8dfbb943ba1707e3d01c**,
and [joint (1)–(4)](overlap_division_joint_dec24.md),
blob **a6eabf5dfdace4684494449f516d7c7c81bdc2af**.
Keep the single real target of [target (2)](overlap_division_target_dec24.md).
There is no mass or bare coupling adjustment in the extraction below.

## 1. Fixed physical data

Use $d=3^i$, $a^{-1}=n_0 L^N$, $y=x_N$ and the simultaneous
cutoff onsets of [moments §1](overlap_spectrum_moments_dec25.md).
We prove subsequential convergence in the following experiment.

* Take any fixed degree in the 24 odd and six even
  physical insertions of continuation §2, with the
  specified single orientation matrices, double insertion
  preimages and scalar subtractions. Include all orders
  of their products. Alone use the original microscopic
  prescription $F_N$. In joint tests with the other
  families use the birth at $t=\lfloor(\log_L\log y)/8\rfloor$
  and the incident corrections in angles §1.
* Use the whole table of [contacts §1](overlap_spectrum_contacts_dec25.md).
  A fixed physical width is $ah=3^j/32\le d/32$ for
  an integer $j$. Every finite list of these widths is
  present for all sufficiently large $N$. Keep the
  common origin, spin lifts and signed orientations.
  Use cell constants for actual noisy fields and also
  allow the noiseless fine profiles, Lipschitz within
  their cells. Include the local columns and fixed
  physical rays on the lifts of contacts. Also admit
  tree tests with $ah\to0$ as specified in §3.
* Observe any of the fixed grid and polygon products
  of angles on those lifts, retaining subdivisions and
  reversal. Include the gauge averages of [widths (1)](overlap_division_widths_dec25.md)
  with fixed positive physical widths or fixed microscopic
  widths. In the latter case use translates of a fixed
  stencil and a continuous compact profile. At fixed
  positive widths use fixed discrete data, including
  bounded Borel tests of the actual products.

The limit is a product in **source** order. Denote by
$F_d$ the subsequential limit of $F_N$ constructed in
§4. The other factor is the following joint measure
on the observed products.

1. Use the grid and polygon Haar law of §2. Form the
   mixed matrix by the table of contacts with $a^4$
   times the fine site sum replaced by integration
   in physical volume. For example, on the intersection
   $B'$ of two fixed cells the term is
   $$
        \int_{B'} f_i(X)^T C^{-1}G_{ij'} f_{j'}(X)\,d^4X ,
   $$
   where $G_{ij'}$ acts on the color slot in the table,
   from the ordinary to the equation frame. Use the
   identity or zero for the two ray cases and the common
   numerical matrix of moments (2) for the local
   contractions. For a tree profile of [profiles (2)](overlap_division_profiles_dec24.md)
   use $w_{h,X} f_{h,X}/(ah)^2$ in that cell. This
   recovers its fine weight exactly. For tree rows
   whose physical widths shrink use §3.
2. Use the same pairing for two noisy ordinary labels,
   on each ordered width pair multiplying it by
   $\min(ah,ah')/2$ at the limiting widths. If either
   of those widths tends to zero this term is zero.
   No other label has this birth term.
   Take the exponential with mixed coefficient one
   and ordinary skew coefficient one half, as in
   joint (2). There is no equation square.
3. Multiply by the exponential of the gauge averages.
   Use the fixed grid products, and for fixed microscopic
   widths use the identity value of each stencil times
   the integral of its profile. Project this whole
   measure onto the observations. The same independent
   increments are used in all factors.

In particular convergence here is in variation on
every one of the fixed output graphs, coefficient by
coefficient. The result holds in the summed radii
on a fixed list strictly inside the bounds of
continuation and angles. No increasing volume limit
of $F_d$ is used.

## 2. The limiting comparison on fixed grids

For a finite set of fixed positive widths, use the
finest of them and of the fixed straight grid observations.
The tree connector between two of its coarser corners
is an ordered product of this grid, since the remaining
digits are all at least this large. The same assertion
holds for the two surviving straight connectors.
After the error in angles (1), fixed observations
can be obtained by projecting its full, finer grid.
Every fixed positive-width gauge average is in its
unchanged exponential eventually.

Under fine product Haar, first split at collinear
endpoints in the polygon as in [geometry §1](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md).
Each nonaxial representative has a bond unused by
the others and by the fixed grid, by the interior
choice of angles §3. Integrating that bond makes
the representative independent Haar, even when
a connector shares other bonds. Only the straight
grid and the axial representatives remain. Split
them where they share a line, at their **actual
rounded sites**. Give the distinct nonempty intervals
independent fundamental Haar products. This is exact
by disjointness of the sets of bonds. Multiply in
order for every original argument and invert on
reversal. A new subdivision preserves this law by
Haar convolution.

Here is the stabilization of this prescription.
Use time centered on the link plane for the radial
rule, with the given half-step shift, and the
integer layers of the measured grid. In a fixed
lift each polygon coordinate a positive distance
from a fixed grid coordinate eventually stays on
the same side. At equality the spatial rounding
is exact and the two possible time layers differ
by one fine unit. Keep the actual choice. With a
constant choice at ties the relative order and
identifications are eventually constant. More
generally retain a subsequence fixing all such
finite offsets at the countably many positive-grid
coordinates and their period translates. For two
polygon coordinates the common rounding gives
equality at equality and preserves strict ordering
eventually. These are all comparisons needed on
axial lines. In particular an extra one-bond interval
can have its own independent Haar factor. This
finite incidence prescription also works for every
fixed real polygon on the same sequence. Its
threshold can depend on that polygon.

At fixed data the contact sums over cell intersections
converge with error at most $C a$, by partition into
mesh cubes, the Lipschitz bounds and the boundary
strips. Spin signs are transported before comparison.
The discrete coefficient of a common birth is exactly
$$
           a(\min(h,h')-1)/2
                =\min(ah,ah')/2-a/2 .
$$
This gives the first two rules uniformly in the
finitely many Haar products. For a fixed microscopic
gauge stencil use [the joint face bound (1)](../joint65_20261211/overlap_physical_tails_dec12.md),
blob **92039632f5cde84b7544a7acff655c59e5091c05**.
Take threshold zero there and just the vacuum
coefficient. With $E_f=1-\operatorname{tr}_{\mathbf2}(U_f)/2$
this gives
$$
       \log\mathbb E_0\exp\left(
             \frac{\beta}{16}\sum_{\substack{f\\\mathrm{faces}}} E_f
                       \right)\le C n^4,\qquad
       \mathbb E_0 E_f\le C'/\beta .                                \tag{1}
$$
Use Jensen, positivity and translations separately
in each orientation. The hypotheses on $\beta/\log n$
hold by moments §1. Gauge fix on a tree of the
fixed enlarged stencil. Each residual edge is a
loop in a contractible box, a product of a bounded
number of conjugate faces and their inverses by
successive coordinate interchanges and backtracks.
Since $\|1-U_f\|_{\rm op}^2=2 E_f$, the expected
distance of every such product from identity is
at most $C/\sqrt\beta$ by the triangle inequality.
The gauge-invariant Lipschitz stencil therefore
has mean within $C/\sqrt\beta$ of its identity
value. Use convergence of the profile sum in the
actual mean in angles (1). This proves the third rule.

## 3. Shrinking cells

In any finite collection of tree tags also allow
widths with $ah\to0$. Use bounded Lipschitz
physical profiles in a common frame on the
fundamental domain, with the given spin
transitions. Sample them at the fine sites or
at the lower corners, the latter for actual
retained fields. For two shrinking tags take
the ratio of the smaller width to the larger
to have a limit $\lambda\in[0,1]$. This includes
arbitrary fixed microscopic widths, in particular
the original unblocked tests. The mixed
equation-ordinary coefficient between such
tags is
$$
                    \lambda^4\int f_i(X)^T C^{-1}
                                      f_{j'}(X)\,d^4X .             \tag{2}
$$
Between a shrinking tree and a fixed positive
width tree it is zero. Other types are already
covered by contacts. The statement for shrinking
cells requires the indicated profiles. Concentrated
unit vectors in the counting balls need not obey (2).

Indeed write $u\le v$ for the two physical widths.
In each larger cell expand the mixed entry over
its smaller cells. The signed connector from the
smaller-cell corner to the larger-cell corner is
the actual tree product. Its coefficient in the sum
has norm at most $C u^4$. For unequal corners
rotate all smaller-grid sites off the larger grid,
leaving the latter sites fixed. Each term is linear
in the adjoint at **one distinct** smaller corner.
All internal rotations telescope. Thus the sum of
these terms has squared Haar norm at most
$$
                     C(d/u)^4 u^8=C d^4 u^4 .
$$
This bound is before multiplication by the other
Haar factors. For a fixed list all comparison
entries are bounded in this calculation, including
those at the shrinking widths, so convergence in
$L^1$ suffices for the joint result with an
arbitrary bounded graph test. Equal corners occur
once per larger cell and give the identity on the
chosen lift. Their sum has absolute bound
$C d^4(u/v)^4$. For $v\to0$ it equals
$$
       (u/v)^4\left\{
         v^4\sum_{\substack{X\\\mathrm{larger\ corners}}}
                      f_i(X)^T C^{-1} f_{j'}(X)+O_d(v)\right\}
$$
where the last error has modulus at most $C_d v$.
This proves (2), including the equal-width case.
The birth factor has modulus at most $u/2$.

One can include a prescribed countable collection
of shrinking sequences with no initial ratio
hypothesis by extracting all pairwise ratios at
once. Also include any such countable collection
of shrinking gauge widths with fixed smooth
invariant stencils and continuous physical
profiles. Take weak limits of the actual unmarked
laws on each fixed finite stencil by a diagonal
choice. Indeed these are probabilities on finite
products of compact metrizable groups. One can
use a countable dense set of continuous functions
there and extend by the uniform norm. The
translations at a fixed width have this same law
by the spin seam change of variables. The
coefficient replacing the average is the limiting
stencil expectation times the profile integral.
To see this also for widths $u\ge ah_{\rm grid}$,
where $h_{\rm grid}$ is the varying fine width
chosen in angles, the vacuum case of angles (1)
gives the Haar mean up to an error tending to
zero. In the comparison at such a width the
variance about the Haar mean is at most $C_d u^4$
by the intersecting stencil count of angles §1.
Use Cauchy–Schwarz before multiplying by the
other fixed bounded factors. Below that threshold
angles already uses the unmarked mean. This
argument does not identify all intermediate
shrinking stencil means with the identity value.

## 4. The current and pair functional

Let $b\ge1$ be the number of independent current
and pair labels, counting each even insertion once.
Use multilinear coefficients on distinct labels,
with $C^4$ physical norms as in scalar §1. Assign
each label radius $r/(8b)$ for unit profiles.
For the coefficient $F_N(f_1,\ldots,f_b)$ in
that order, scalar (7) and homogeneity give
$$
 \boxed{\displaystyle
   |F_N(f_1,\ldots,f_b)|
      \le e^{C_B r^2+(M+w_0+C K r)V_0}
           (8b/r)^b\prod_{j=1}^b\|f_j\|_{C^4}.}                     \tag{3}
$$
Here $V_0=(n_0 d)^4$ and $w_0$ at an unselected
period uses its own fixed deficit in target (2).
Formula (3) keeps that dependence explicit.
Use the same test space and normalization for
the degree-zero scalar, which is one after
division. Every correction is multilinear in
its own original slots. This follows from
[collision (3)–(6)](overlap_division_collision_dec24.md)
and scalar (3),(6) before the exponent is
expanded. In particular (3) applies with
arbitrary relative positions of the supports.

At each fixed period use a countable dense set
of smooth test profiles in the $C^4$ topology,
for instance finite rational-complex Fourier
polynomials on the torus with the spin shift
in the antiperiodic coordinate. Enlarging the
support box to cover the fixed torus is allowed
in (3). Use all degrees and orientations. By
(3) each sequence of complex coefficients is
bounded. Take a converging subsequence for the
first, then for the second within that one, and
continue, retaining the diagonal. Include
**all periods**, the finite rounding choices
of §2 and the optional countable data of §3
in this one selection. Use subsequences of
continuation §4, so $t$ still increases.
A telescoping difference in the arguments
of (3) proves convergence on all the remaining
smooth products with the same bound. It also
gives uniform convergence on compact sets
of the test topology at fixed degree, using
a finite net. This defines $F_d$ simultaneously.
No choice based on the other graph or source
arguments is required.

By angles (1) the full difference from the
product of §1, before replacing $F_N$ there
by $F_d$, is bounded on fixed lists by the
sum of the following errors.

* The comparison costs $C(y^{-1/100}+L^{-(t-1)/40})$.
* The multiplier change costs its variation
  error in §§2–3 times the fixed bound in
  continuation (4). Products of the finitely
  many entries use telescoping, or the
  exponential estimate in the coefficient
  norm on bounded balls.

Both tend to zero. For commuting variables
use separate labeled copies and then the
factorial denominator at each power, as in
[spectators §2](overlap_division_spectators_dec25.md).
At half radii the total error from discarding
degrees at least $l$ is bounded by $2^{-l}$
times the two bounds at full radii, also in
the limit by taking finite partial sums first.
This proves the claimed summed convergence.

## 5. Independent widths, distributional tests and order

For arbitrary fixed deterministic sums over
the positive grid widths in joint (1), take
the finite restrictions present at the cutoff.
Use both squared budgets there on the infinite
list, the second only for noisy ordinary tags.
For the profiles (2) of profiles use the
corresponding square sum of the weights, with
bounded unit data Lipschitz within each fixed
cell. Truncations converge in the indicated
norms. At fixed ordered degree the difference
of coefficients with one tag truncated is
bounded by a constant times the norm of its
tail. Indeed divide that tag by this norm,
apply angles (1) with the full orbit bound
of [forest (2)](overlap_division_forest_dec25.md)
and continuation (4), then restore the factor.
This uses no sum of absolute weights over
corners or levels. Telescope over the fixed
tags, take the limits on finite truncations
and then remove the truncations. The same
degree tail argument applies. Thus no
small-width tail in these deterministic
data is left unidentified. A varying family
with merely bounded norms has the uniform
estimate, without asserted convergence.

For $b$ smooth profile slots of any of the
fixed types, including the compact supports
of the rays, take the product bound (3) with
the enlarged fixed constant from angles (1)
for the elementary and gauge slots. Use
$C^4$ throughout, which dominates the
counting, supremum and Lipschitz costs at
each fixed width. Keep the other data fixed.
For a smooth joint test on these $b$ slots,
localize on a finite family of product charts,
using the prescribed spin lifts, and extend
each compact piece by zero to a larger periodic
box. Multiply its separate Fourier modes by
fixed smooth cutoffs equal to one on the
relevant projections of its support and
contained in the allowed charts. At frequency
$m\in\mathbb Z^{4b}$ the product bound costs
at most $C_{b,d}(1+|m|)^{4b}$. Integration
by parts in a component of largest absolute
frequency gives
$$
 \begin{aligned}
    |\widehat f(m)| &\le C_{b,d}
             (1+|m|)^{-10b-2}\|f\|_{C^{10b+2}},\\
    \sum_{\substack{m\in\mathbb Z^{4b}\\\mathrm{Fourier\ modes}}}
              (1+|m|)^{4b}|\widehat f(m)|
          &\le C'_{b,d}\|f\|_{C^{10b+2}}
            \sum_{\substack{l\ge0\\\mathrm{frequency\ shells}}}
                 (1+l)^{-2b-3} .                                  \tag{4}
 \end{aligned}
$$
The shell count is bounded by $C_b(1+l)^{4b-1}$.
For example one may use the maximum norm
in (4). This gives absolute convergence in
the variation norm of the output measures,
uniform tails for the joint unit ball, and
convergence by finite Fourier truncation.
At finite cutoff it agrees with the original
joint evaluation since the finite sums,
products and jets through order three act
continuously on that expansion. It is
therefore independent of chart choices.
The same argument restricted to the
separated open set gives the limit there.

All sublist restrictions and graded permutations
pass through these limits by multilinearity and
the corresponding polynomial identities at
finite cutoff. Use left sources throughout.
When changing to field order with $p$ odd
labels the factor is $(-1)^{p(p-1)/2}$.
For disjoint supports the degree-two preimage
at the original bare birth vanishes by
[the diagonal prescription](overlap_division_collision_dec24.md),
since it uses the two original values at
one point. Each scalar subtraction involving
two disjoint supports vanishes by scalar (3).
The individual even scalars and orientation
matrices remain. No contraction of a quartet
has been omitted on passing to the integrated
limit. The argument controls the **sum** of
the saturated and nonsaturated contributions.
It does not pass a spectral projection through
matching (12), prove uniformity of (3) as
$d$ grows, or supply the additional generators
and Ward normalizations of D04.2.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
