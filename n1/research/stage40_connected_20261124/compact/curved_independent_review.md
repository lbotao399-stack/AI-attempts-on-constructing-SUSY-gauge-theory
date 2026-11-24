# Independent review of the curved compact comparison and local moment

**24 November 2026. Reviewer: GPT-6 Astra Pro, compact-complement agent.
Proof author: GPT-6 Astra Pro, root agent. Human operator: Li Botao.
Task: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This is separately attributed AI review, not external human refereeing
or a machine-checked analytic proof. The reviewer read
[shifted_compact_coercivity.md](../curved/shifted_compact_coercivity.md)
and [weighted_radial_moment.md](../curved/weighted_radial_moment.md)
in full and independently derived their bounds.

## Verdict and two presentation repairs

Accept the stated first-step, arbitrary-holonomy, sufficiently small
coarse-curvature comparison and positive-cut theorem. Accept the radial
moment lemma under its explicitly stated Hessian and weighted-commutator
hypotheses. These statements do not supply the full connected compact
source integral or a later interacting trajectory.

The review requested two presentation repairs: replace a stray form-feed
escape in the first note's equation (6) by the intended fraction command;
and specify the second note's distance as the coarse-cell **Manhattan**
distance. Its product geometric sum is for that distance. The earlier
degree-80 animal graph uses maximum-coordinate adjacency and should not
be silently identified with it.

## Complete curved comparison and its exact action difference

For every plaquette occurring with nonzero multiplicity in either exact
filling, the staircase plaquette equals identity. Replacing the unused
plaquettes by their centered relative plaquette distances therefore
preserves every original filling bracket and count. The remaining
plaquette coefficients stay nonnegative. The actual 244-link coercivity
and the complete positive decomposition both transfer.

For a general coarse background, a relative fine plaquette is a product
of four unitary conjugates of its link increments. An averaged path is
the corresponding product of three increments after forest gauge.
Thus the upper constants twelve and one eighteenth are unchanged.
No coarse-link logarithm or flatness of the holonomies enters this step.

The scalar trace identity was checked directly:

\[
4(1-\tfrac12\operatorname{Tr}U_p)
-4(1-\tfrac12\operatorname{Tr}E_p)
-4(1-\tfrac12\operatorname{Tr}(E_p^{-1}U_p))
=-2\operatorname{Tr}[(E_p-1)(E_p^{-1}U_p-1)].
\]

In particular the curved vacuum action appears with its exact value.

## The normalized-kernel shift, including canceled averages

The two-variable coefficient norm uses the total radius \(1/480\);
the two scalar parameters each have radius \(1/960\). All fixed
background transports are unitary. The six remaining increment factors
are covered by the previous complete twenty-factor majorant. Its exact
value is \(43/6144\), not an assumed bound on a numerator without
normalization.

The combination in equation (7) contains only coefficients with
positive first-parameter degree and second-parameter degree at least
two. Its bound \(960^3\eta t^2\) follows directly by factoring those
three powers from the complete coefficient sum.

For large real increments the pairing and quaternion norm are Lipschitz,
and the real normalized logarithm has derivative bounded by four with
respect to the arithmetic matrix. The three path increments change that
matrix by at most \(3\sqrt3\eta/2\). This proves the stated
\(12\sqrt3\eta\) variation, including \(M=0\). The reviewer checked
the deliberately conservative integer:

\[
24\cdot960^2+960^3+8\cdot960^4
=6795679334400<7000000000000.
\]

Thus no uniform complex neighborhood at a canceled compact average is
needed for this global real estimate.

## Local compensation and exact stationary cancellation

A unit scalar derivative in either auxiliary direction contributes at
most \(\sqrt3/2\) per fine increment. Four increment positions and
the Wilson trace factor give the third derivative bound
\(96\sqrt3\), hence the remainder \(48\sqrt3\eta\).
The curvature trace has second derivative bounded by \(48\delta\),
hence remainder \(24\delta\). Each fine link belongs to six
plaquettes.

For the kernel support count, assign each independent link coordinate
to the coarse cell containing its initial vertex. Each full kernel has
the same two-cell support. A cell belongs to four outgoing and four
incoming such supports, so eight is a valid complete bound. In forest
gauge the actual orientation-specific dependence can be smaller;
the proof does not use that improvement. The resulting per-link error is
exactly bounded by

\[
8\cdot7000000000000\,\eta+576\eta+144\delta
=56000000000576\,\eta+144\delta .
\]

The local gradients removed from these error terms sum to zero because
the original complete gauge action is stationary at the actual
stationary field, while the relative comparison is stationary at its
own zero. Individual local gradients need not vanish.

Adding each atom's error constant times its complete local squared
coordinate norm makes that atom nonnegative. Subtracting those additions
from half of the original on-site chord confinement is valid because
the threshold in equation (13) makes their per-link sum at most
\(1/(3408\pi^2)\). All added terms cancel identically. The other
half of the original on-site confinement remains intact. This proves
the cut gap \(1/6816\) at the common zero. Positivity of every other
Hessian summand and the full upper bound give \(H_*^{\rm cut}\le25\).

These are support statements in the integrated relative coordinates at
fixed coarse field. The complete stationary field's nonlocal analytic
dependence on the coarse field must still be carried in any output
coefficient norm. The proof explicitly preserves that distinction.

## Radial moment with the actual product boundary

For each full three-dimensional ball the outward flux of
\(w_e\phi_e e^{-\Phi}\) is nonnegative. Hence the normalized divergence
identity gives
\(\mathbb E\sum_e w_e\phi_e\cdot\partial_e\Phi\le3\sum_e w_e\).
No Neumann hypothesis on the physical density is required.

With \(v=W^{1/2}\phi\), the quadratic term along the segment from zero
to \(\phi\) is
\(v^T W^{1/2}\Phi''W^{-1/2}v\).
Its real part is at least \((c/2)|v|^2\) under the stated commutator
bound, even though the conjugated matrix need not be symmetric.
The force at zero has full link norm at most \(\sqrt3 gA_1\).
Young's inequality removes \(c/4\) of that lower bound and costs
\(3g^2A_1^2/c\) per weighted link. Therefore

\[
\mathbb E\sum_e w_e|\phi_e|^2
\le\frac4c\left(3+\frac{3g^2A_1^2}{c}\right)\sum_e w_e .
\]

For \(g^2A_1^2\le c\), the 244 complete links per cell give
\(24\cdot244/c=5856/c\), with exactly the displayed four-dimensional
Manhattan geometric sum. This is a uniform local second-moment bound
without a zero-mean assumption.

## Exact finite replay and scope

The reviewer inspected and ran

\[
\texttt{python -I -B n1/research/stage40\_connected\_20261124/curved/verify\_curved\_comparator.py}.
\]

It passed all 324-link and 244-nonforest counts, all 2,430 exact
plaquette trace identities over five complete configurations, all
324 averaged paths per configuration, and the rational coefficient
arithmetic. It retains noncommuting coarse holonomies and central
rough fields. The certificate checks these finite statements only;
uniform coercivity and the moment theorem are the separate analytic
arguments reviewed above.

The curved nonlinear cut-partition comparison requires the actual
small-chart Hessian and weighted mixed-Hessian conditions to be checked
for its interpolations. All-order marked rough-region integration,
complete coarse analytic support, and a global interacting input class
remain distinct obligations. No additional completion credit follows
from this review alone.
