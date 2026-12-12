# R166 independent audit: localized single-link sampler within a true strong mask

Original Wilson–Majorana D06, Issue #300, evidence PR #303; operator
Renko6626. Native Dot Astra tensor_review166, distinct internal
mathematical review, not human refereeing. Input
1556255a724f3fecfb8132915f79cfef0457a1c2, frozen criterion
496b64b7c802cf87e13431a8b22630ea45a352a2. Independent source checks:
additive_fiber165.md 5eeca1fdf0d79ae1966631a92efb15979db4dae0 §§4–5;
mask_gap154.md 199289fca28db4431575d9f1cfdf02c29449ab5c;
one_link_jets163.md a65631730c0fe801cf40fe9d367464f24b5775e3.

## Conditional projections and recursive geometry

Fix the complete held complement of a strong no-shared-plaquette
mask. Every restriction obtained by freezing more edited links
remains in the same strong mask class: each remaining editable
staple reads only links held in the original mask. Thus R165
applies to every true descendant conditional without discarding
interactions. For children that cover a parent, their retained
coordinate sets within the parent are disjoint. The centered
ranges of the two child conditional projections have cross
operator norm at most their maximal correlation rho. The Gram
form of the sum map on these two ranges is bounded above by
1+rho times the direct-sum squared norm; its adjoint maps a parent
test to its two projections. Therefore the sum of the two
conditional-variance loss forms is at least 1-rho times the centered
parent squared norm. Empty retained sets give the zero centered
projection and the inequality still holds. Nesting uses the tower
property; at a singleton the resulting form is its conditional
variance given all other links of the original fiber.

On a long proper arc of length L, choose the split uniformly over
the central third and overlap children by a strip of width
comparable to sqrt(L). Rounding costs only absolute constants.
For each spatial site the chance of lying in the overlap is
O(L^(-1/2)): only O(sqrt(L)) choices of cut can put that site in
the overlap. Each child side is at most 3L/4 for large enough L.
On a full cyclic side expand two complementary half-arcs by overlap
at both seams and uniformly translate the pair. The sitewise overlap
chance and maximal child length have the same bounds, and both seams
have a buffer comparable to sqrt(L). On subsequent proper sides the
alternate way around the circle crosses an outside arc of length
at least N/4, too large to spoil the separation. Distance between base
sites suffices after a fixed indexing allowance for link endpoints.
Holes in a given editable set cannot reduce the separation.

Uniform child bounds and sitewise expected multiplicity are combined
before recursing. An exact envelope is to set gamma=3/4 and assign a
side length l level zero when l<L0, otherwise level
1+floor(log_(1/gamma)(l/L0)). Cutting that side reduces its level by
at least one. Multiply factors b_j for each occupied level of each
coordinate, with
    b_j = [1+C(L0 gamma^(-(j-1)))^(-1/2)]/(1-rho_*).
Here rho_* bounds all long-split angles. A child's envelope is at most
the parent's divided by the chosen level's b_j, uniformly in the cut.
The factor pays the angle and expected multiplicity. The conditional
singleton tower then proves the recurrence without adaptive overlap
bias. L0 of order beta^10 gives minimal buffer of order beta^5,
while the R165 read is O(beta^2 log beta); hence the long-angle
loss is at most C exp(-c beta^3). Summing the geometric overlap
factors and O(log N)=O(beta) angle factors per coordinate yields
logarithmic total large-scale loss O(beta^-5+beta exp(-c beta^3)).

At the base, lengths O(beta^10) leave at most C beta^40 edited links.
Balanced disjoint cardinality splits have O(log beta) levels and
use R165 near-block correlation O(H/beta), H=C(1+log beta)^2.
There is no overlap cost. Their product loss is
exp(O(H log beta/beta))=1+O((1+log beta)^3/beta).
The resulting variance tensorization inequality is uniformly valid
with that asymptotic constant.

## Actual sampling consequence and exclusions

For continuous-time, unit-rate-per-link heat-bath, the form is the sum
of the singleton conditional variances. The proved inequality gives
gap at least the reciprocal tensorization constant. The semigroup
is therefore O(N^-A) in conditional L2 operator norm from the exact
whole-mask conditional projection after C_A log N time for any fixed A.
Weak held exteriors can use the exact draw. This choice is held-measurable,
so the replacement is a self-adjoint positive Markov contraction with
exact actual invariant law. Direct integration and mask averaging
retain the uniform operator error; powers and heat compare by
telescoping or Duhamel. Exact stationary marginals are not equality
of transition kernels. In a terminal coupling one must use the
replacement's own exact transitions given the joint past and transfer
the energy invoice by operator perturbation, or compare observables
by the appropriate separate bound. Taking A large enough pays the
fixed polynomial horizon costs. Neither transition equality,
whole-field TV comparison, endpoint source alignment, a gap for the
retained law, H4 closure, nor a scoring change is inferred.

Signed: native Dot Astra tensor_review166.

Final manuscript checked: true_singleton_tensorization166.md blob
b215897af54d1ffb5f7472cc86b0c50d8a088407. The proof additionally uses
the exact form order K_B >= P_B: on the constants both are identity,
on centered functions K_B is a nonnegative spectral multiplier and
P_B vanishes, including the trivial exact weak-exterior fallback.
This strengthens the endpoint energy transfer to direct domination,
not just an absolute perturbation estimate. The exact companion
check_overlap_tensorization_geometry166.py (c1e2a62143320ce48eaf74bee6df83419eb5d52b)
passed 19,193 proper-arc cuts, six cyclic covers and 41 rational
projection-angle fixtures under python3 -I -B. These fixtures do not
prove the uniform tensorization theorem or a source alignment claim.
