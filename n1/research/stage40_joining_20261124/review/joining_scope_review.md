# Independent scope review of the joining interfaces

**24 November 2026. Human operator: Li Botao. AI reviewer: ChatGPT,
GPT-6 Astra Pro, scope-review agent.**

Task: Issue 27, Wilson–Majorana, unchanged C12/C13.
Input commit: 3a1ef24ce9aa14136449c3935b159c9be1332f9c.
This is a separate AI review of the other authors' named results.
It is not external human refereeing or formal verification.

## 1. Actual compact reference with a changing normalized measure

Reviewed:
[analytic_normalized_compact_reference.md](../background/analytic_normalized_compact_reference.md),
by the background-locality agent.

The complete compact reference is legitimate. Haar translation of each
of the 244 separate fine links makes both normalization factors exactly
independent of the coarse background. The repeated use of a coarse link
at twenty-seven offsets does not couple the fine integration variables.
The compact domain is fixed. Entire dependence on the twelve local
coarse increments and the real identity imply the same constant
normalizer holomorphically; no complex Haar change of variables is used.

I independently checked the constants in the complete measure bound.
The two elementary Haar integral bounds give exactly

\[
 \frac{e^{-h/2}Z(h/2)}{e^{-h}Z(h)}
 \le
 \frac{\sqrt{2/\pi}(h/2)^{-3/2}}
             {4h^{-3/2}/(3\pi e)}
 =3e\sqrt\pi.
\]

The stated choice of k and r gives p at least exp of minus nu and
the half-good-weight ratio at most exp of nu. The complex estimate
for the good weight retains half of its real damping. Its exponent
cost three halves plus the reference-density cost one tenth is
exactly eight fifths. Hence the integrated weighted supremum in
equation (17) is bounded as claimed.

The twelve-coordinate Cauchy series is the complete geometric sum,
including arbitrary degrees. Substituting the stated radius gives

\[
 e^\nu+e^{8/5+\nu}
          \left[e^{-8/5}(e^\nu-1)\right]=e^{2\nu}.
\]

The nonconstant measure coefficients have zero total mass, but their
nonzero total variations are retained. This resolves the particular
changing-measure omission identified in the preceding packet for this
actual product reference.

In the product contraction, unused fine cells integrate to exactly one
at every background. Selected cells pay their full measure-valued
coefficient norm. A shared coarse variable causes coefficient
convolution, not a new probabilistic independence assertion. The
reference's outgoing coarse links and endpoint cells must be included
in every affected support, as the author states. With that convention,
equations (22) and (23) follow from the previous connected grouping.

**Verdict:** the complete normalized-reference coefficient theorem and
its conditional weighted-product application pass review. The radius
is coupling dependent. This theorem does not prove that the actual
Wilson cross-cell compensator meets the small weak-factor condition,
nor does it establish later-depth physical input membership.

## 2. Quantitative obstruction to putting the entire compensator in the weak ball

Reviewed:
[cross_cell_compensator_obstruction.md](../background/cross_cell_compensator_obstruction.md),
by the background-locality agent.

The selected transverse links lie in distinct complete cells and are
both nonforest variables. Their unique common positively oriented
plaquette contains both with positive sign. No normalized kernel block
contains both, including in its denominator, because its nonforest
path variables have the common kernel direction.

I independently executed the author's exact geometry and symbolic
program while intercepting its output-file write. The resulting
certificate text equals the published draft certificate byte for byte;
no author's proof or certificate was modified. The execution checks:

| Quantity | Exact result |
|---|---:|
| Fine sites | 1296 |
| Complete coarse cells | 16 |
| Forest links per cell | 80 |
| Nonforest links per cell | 244 |
| Positive plaquettes enumerated | 7776 |
| Kernel paths enumerated | 5184 |
| Common plaquettes of the selected links | 1 |
| Kernel blocks containing both links | 0 |

The finite-coupling mixed Wilson contribution is the displayed
trigonometric expression, not only its free coefficient. Its bound is

\[
 8\frac78\frac{47}{384}=\frac{329}{384}.
\]

The complete Pfaffian Hessian theorem pays at most half of this number
on the stated positive coupling interval, leaving 329/768. A product
reference has no mixed logarithmic difference between the two fine
cell arguments.

The asserted weak ball would instead give a mixed difference at most
two e times b times exp of minus six b. Its maximum over every
positive b is one third. Thus the gap in the contradiction is exactly

\[
                    \frac{329}{768}-\frac13
                                      =\frac{73}{768}>0.
\]

The principal logarithms used in this bound are legitimate because
every mixed label has Mayer factor modulus at most one twenty-fourth
throughout the rectangle. Any constant branch difference cancels in
the mixed four-value difference.

**Verdict:** this is a valid obstruction to the stated all-weak placement
of the complete compensator for the actual first Wilson block. It does
not forbid resumming the cross-cell quadratic or treating it in a
separately controlled strong construction. It is not an obstruction to
the target theory.

## 3. Complete connected strong Majorana contractions

Reviewed:
[connected_strong_contractions.md](../fermion/connected_strong_contractions.md),
by the operator-extraction agent, including its corrected-reference
specialization (25a)–(25f).

The matrix differential contraction has the correct minus sign for
left Grassmann derivatives. The derivative acting on the later copy
first produces a minus sign on an ordered two-field monomial; the
displayed operator restores the covariance. The two off-diagonal
replica blocks remove the factor one half exactly. There is no missing
factor two per tree edge.

The finite multigraph argument proves the full interpolation identity.
At a forest interpolation, different components have zero cross
covariance; their complete expressions are even, including the shared
external source algebra. Component factorization and partition
inversion therefore give the stated connected tree formula without
dividing by any individual scalar Gaussian moment.

The minimum-on-path replica matrix is positive semidefinite with unit
diagonal. Tensoring its unit Gram vectors with the existing complete
covariance vectors preserves the coefficient Gram constant at arbitrary
vertex number. Expanding those vectors before the scalar inequality
retains every background coefficient and attachment support.

The existing unit of fine-field radius suffices for all ordered
derivatives:

\[
 (N)_d(h-1)^{N-d}
       =d!\binom Nd(h-1)^{N-d}\le d!h^N.
\]

The strong compensation cost consequently retains the coefficient 576
per fine site; no enlargement of h is hidden. The exact tree-degree
sum is also correct:

\[
 \sum_T\prod_i d_i!
       =(n-2)!\binom{3n-3}{n-2}.
\]

For the rooted rare-label bound, keep the incoming fine endpoint fixed
when summing a child subtree. The sum of its remaining ordered
derivatives is bounded by the full derivative bound. The label sum at
that endpoint is then bounded by epsilon and the connecting covariance
row or column by Lambda. This order is necessary; replacing a row
sum by a pointwise bound before summing endpoints would lose control.
At the first vertex, summing labels with a prescribed deterministic
anchor is bounded by the same rooted intensity. One additional spatial
exponent pays the distance from that anchor to any final root, including
a root in a residual attachment. The displayed geometric bound in
equation (19) follows.

The corrected-reference specialization matches the law of the companion
moment theorem. Its half-moment scalar budget is required jointly on
the union of collars. The text explicitly avoids multiplying this
budget at overlapping sites. It still freezes the real reference law
when taking insertion coefficients; derivatives of the correlated
measure are not supplied by the Gaussian identity.

I independently replayed the exact finite program, intercepting its
certificate write. Its output matches the existing certificate bytes:

| Finite check | Exact count |
|---|---:|
| Direct source coefficients compared | 192 |
| Edge/tree covariance-derivative coefficients compared | 1152 |
| Covariance interpolation monomials through total degree eighteen | 1330 |
| Labelled trees enumerated | 280392 |
| Complete original source generators in the tensor identity | 36 |

The all-source statement is an exact six-factor internal tensor
identity together with the complete interpolation polynomial test.
It does not enumerate all two-to-the-thirty-six source subsets
separately. There is no spatial collar factorization in that test.

**Verdict:** the exact connected Gaussian identity, its complete
coefficient estimates, and the conditional integrated rooted bound pass
review. A connected Gaussian block is not yet a connected block of the
full gauge-integrated measure. The outer Pfaffian, retained Gaussian,
source cross term, and source-source contact in (1a) must remain.

## 4. Exact compact local whitening and the Cayley pole

Reviewed:
[exact_compact_whitening_and_cayley_pole.md](../compact/exact_compact_whitening_and_cayley_pole.md),
by the coordinating agent.

The radial formula is exactly stereographic dilation on all three
Lie-algebra directions. Its rational expression extends smoothly to
minus identity, its inverse replaces s by one divided by s, and its
full Haar Jacobian is the stated field-dependent ratio. The normalized
radial Haar integral is pi divided by sixteen before multiplication
by sixteen divided by pi.

The compact shear is a conditional right Haar translation with exact
inverse parameter minus t. The clarified transport insertion must be
independent of the updated link. A path containing that link would not
inherit this conditional-translation proof merely from locality.
The three-shear tangent product and the subsequent full six-dimensional
quadratic identity are exact.

The compact control action's Hessian can also be checked directly from
its mixed second variation. The two separate trace terms contribute
two identity blocks each. The product trace contributes one identity
to each diagonal block and one identity to each cross block. Thus its
full Hessian is the displayed matrix with diagonal three and
off-diagonal one, tensored with all three Lie-algebra directions.
The shear/radial composition transforms this full matrix to identity.
The complete nonlinear action and the nonconstant Jacobian remain.

I independently replayed the exact compact verification program with
its file write intercepted. The saved certificate matches byte for
byte. It checks all thirty-six matrix entries of the whitening
identity, the four center-pair Jacobians, the quaternion and radial
identities, and the full six-dimensional Cayley control.

The Cayley obstruction is exact even for an arbitrarily small positive
epsilon. The full mixing matrix satisfies the stated positive global
quadratic condition, while the first output vector has square minus
sixteen divided by g squared. Its local denominator is therefore

\[
                  1+\frac{g^2}{16}
                                \left(-\frac{16}{g^2}\right)=0.
\]

The specific construction places its radial maps before the entire
shears, so the right-half-plane parameter condition excludes its
radial poles on the original real compact input. The clarified note
correctly requires separate intermediate-image bounds for radial
maps occurring later in arbitrary longer complex circuits.

**Verdict:** the exact compact local maps, full Jacobians, complete
two-link control, and complex Cayley obstruction pass review. This is
not an all-volume circuit for the actual Wilson Hessian and supplies
no interacting closure by itself.

## 5. Finite-depth symmetric compact whitening

Reviewed:
[finite_depth_compact_whitening.md](../background/finite_depth_compact_whitening.md),
by the background-locality agent.

The declared Hessian is the actual first-block, finite-range local
staircase Hessian. The word bounds in the cited stationary-mean note
apply to this Hessian before any stationary-mean substitution. They
include the shared coarse-link appearances and normalized-kernel
denominator. Their complete positive-degree coefficient bound can
therefore be reduced linearly with the coarse radius as in (32).

The fractional polynomial construction is valid. Its coefficients are
positive and at most its fractional exponent after the constant term.
The real spectral and finite-range bounds give a single small
row/column bound on the step matrix, independent of the polynomial
degree. For the residual, the full fractional series raised to the
number of tangent factors has every coefficient equal to one. The
truncated coefficient differences are consequently bounded by one,
which proves the real row/column estimate (14) with the stated fourth
power and exponential tail.

The compact map's inverse fixed point is a contraction in the complete
product supremum metric. Both outside unitary exponentials cost one
half of the change of their anti-Hermitian argument, and the chord
map is Lipschitz with constant one. The same row/column estimates
prove the stated sum and Euclidean sum bounds. No inverse with finite
background dependence is inferred.

I differentiated the three group factors independently. With the
author's left tangent convention, their expression (26) has the
correct adjoint order. Its block diagonal adjoint part has determinant
one, and the remaining real matrix has distance less than one from
identity. Thus the determinant is positive and the full Haar
logarithm is the complete trace-loop series (28).

The inversion identity (23) is also exact. The logarithmic coordinate
map is odd, so its second derivative vanishes. This removes the
otherwise present force-times-second-derivative term in the Hessian
chain rule even at a curved coarse center. The nonzero transformed
linear force and the full higher action remain.

For coarse analyticity, the telescoping matrix-power estimate (34)
and the explicit radius (35) give (36). The coefficient argument does
not conjugate complex increments: at a real center every Taylor
coefficient of a group matrix is a real quaternion matrix, whose
adjugate has the same operator norm. The inverse on determinant-one
matrices is that linear adjugate. The complete chord and exponential
coefficient bounds therefore apply.

The recurrence closes with the claimed constants. When the deviation
is at most one eighth,

\[
 2(1+u)^2\le\frac{81}{32}<3,\qquad
 2(1+u)\le\frac94<3.
\]

Its inductive upper bound is at most one sixteenth. Substitution into
the adjoint factors gives exactly 2239/1800, below three halves, and
the complete tangent correction is bounded by four epsilon. These
are full coefficient estimates, not only pointwise estimates of a
complex matrix.

For each trace loop, the declared balls contain the actual fine and
coarse arguments after every preceding compact layer. Adjacent
factors meet through their original matrix endpoints. The enlarged
radius in (42) pays complete-cell placements and coarse endpoints.
Marking a ball that contains the final root costs at most the loop
length, which cancels the reciprocal length in the logarithm. The
three-dimensional trace and the remaining row sums then give (43).
Thus the claimed Jacobian atoms have genuine connected support.

The scalar stability bound uses both global sum inequalities for the
compact map, so it charges the original changed input cells even
though the output support is enlarged. Its exact square-completion
coefficient is

\[
                          \frac{244\cdot3}{8}=\frac{183}{2}.
\]

Only Jacobian atoms meeting those input cells can change. Twice their
complete rooted norm gives (51), with no exterior-volume remainder.
The true field-dependent Jacobian stays in the exact physical
change-of-variables identity. The text also preserves the required
one-link reference normalization: identity Pauli-coordinate Hessian
uses the exponent with four divided by g squared.

**Verdict:** the exact compact change, real residual Hessian estimate,
complete coarse-analytic Jacobian support theorem, and real scalar
stability consequence pass review at fixed degree and fixed layer
count. The support exponent and coarse radius depend on the degree.
The real residual estimate is not a bound in the pinned complete
joint norm. Neither the map's layer count nor its first-block
finite-range input is silently identified with arbitrary
renormalization depth. Its complete nonlinear/source joining and
later physical-family membership remain unproved.

## 6. Review boundary

The compact-reference result above, the all-depth reference-moment
note authored separately by this reviewer, and a connected fermion
forest lemma have different hypotheses. Their conclusions cannot be
identified without an exact joint construction satisfying all of them.
In particular, the scalar compensation, changing-reference norm,
strong bad-region grouping, and actual later-depth physical family
must remain in that joint statement. No milestone status or score is
changed by this review.

## 7. Packet summary and acceptance audit

I separately read the packet README, acceptance audit and concurrent
work comparison against the reviewed proofs and finite certificates.
The summary now retains the complete strong-source multiplier in
equation (12); 576 times h squared and 46656 times h squared are its
fine-site and whole-cell prefactors, not the complete costs. The
finite polynomial is distinguished from the full fractional power.
The compact map's layer count, first-block input and degree-dependent
analytic radius/support exponent are distinguished from the actual
later physical family and its pinned joint norm.

The source-count statements are exact: the three-site control has
36 original source generators, 192 directly evaluated coefficients,
1152 covariance-derivative comparisons and 1330 interpolation
monomials. Its full source identity uses six exact internal tensor
factors and the complete degree-eighteen interpolation space; it is
not an individual enumeration of 68719476736 subsets. I also inspected
the new compact polynomial script and its certificate. Its six layer
counts and six degrees give 36 finite cases, and its reported combined
convolution and residual count is exactly

\[
 \sum_{M=1}^{6}\sum_{N=1}^{6}
       \bigl[(2MN+1)+(2MN+2)\bigr]
       =4\cdot21^2+3\cdot36=1872 .
\]

The concurrent-work comparison explicitly attributes the already
published core fermion forest result to PR 52 and states the present
independent derivation and quantitative extensions without claiming
that either radius allocation uniformly dominates the other. It
also distinguishes the representations and remaining hypotheses in
PRs 54 and 57, and imports no additional completion from PR 53.
This attribution audit does not independently accept all of those
other pull requests' proofs.

**Integration verdict:** the reviewed packet supports zero new
milestone credit. Its summary preserves scores 25, 26 and 36 and
leaves C12 and C13 partial. The physical scalar budget, connected
changing-gauge-law bound, fixed joint analytic support norm and actual
later-family membership remain explicit obligations. The compact
reference, corrected positive reference and compact change are not
identified as one physical construction without their exact
compensators. No acceptance condition is weakened by these summaries.
