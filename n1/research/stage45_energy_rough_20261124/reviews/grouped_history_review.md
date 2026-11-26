# Independent review of the grouped history reference and charged fermion forest

**24 November 2026, America/Los_Angeles. Human operator: Li Botao.**
**Reviewer: ChatGPT GPT-6 Astra Pro, independent scope/review agent.**
This is a separately attributed AI mathematical review, not human
acceptance. Task `stage45-energy-rough-20261124`,
[Issue 91](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/91),
bounded child of Issue 72. Immutable inherited input:
`8316bf4e302d1e3c734f433907e174c983628666`.

## 1. Verdict

**Pass at the stated reference and conditional charged-forest scopes.**
I independently read the complete
[grouped history reference](../background/grouped_history_majorana_reference.md)
and [mixed Majorana forest](../background/mixed_grouped_majorana_forest.md),
checked their use of the inherited free cell inequality, strong
coefficient inverse construction, curved GOOD mean and precompact
Majorana forest, and replayed the declared exact finite verifier.

The reference theorem supplies an all-compact positive reference for
the actual multilevel history coisometry. Its opposite quadratic stays
in the physical interaction. The mixed theorem applies to specified
complete incoming envelopes and scalar charges; it does not supply the
multilevel scalar precision or physically normalized source denominator.

## 2. Local defect, gap and all history fields

The polynomial used for both starting plaquettes and interlevel
discrepancies has the exact real identity

\[
3-\operatorname{Tr}_{\mathbf3}\operatorname{Ad}W
=4-(\operatorname{Tr}_{\mathbf2}W)^2
=\|I-\operatorname{Ad}W\|_{\rm op}^{2}.
\]

Its complex continuation is the displayed polynomial. The proof keeps
the actual independent link at every history level; unfolding a path
is an estimate of its discrepancy, not a substitution of a different
physical coisometry.

I checked the complete path count

\[
8\sum_{t=0}^{k-1}\frac{3^t-1}{2}
=2(L-1)-4k,
\qquad \kappa_LL\le3.
\]

Together with the full Dirac kernel moment this yields the stated
local error \(K\sqrt T\). The exact square inequality gives

\[
K\sqrt T\le\frac1{4M_L}+M_LK^2T.
\]

The explicit localization choice satisfies

\[
S_2(e^{-\sigma})<2^{165},
\qquad
2\pi^2M_LS_2(e^{-\sigma})<2^{177}L^2<R^2.
\]

The local free gap, square inequality and localization error therefore
give exactly the claimed full reference gap \(1/(2M_L)\). The local
gauge change rotates all three colors and leaves all four spinor
coordinates present. Periodic cover multiplicities, thermal signs and
all windings remain in the argument.

The complex link variation and admitted mass each cost at most
\(1/(8M_L)\), leaving \(1/(4M_L)\). The four-link polynomial variation
uses \(3(e^{12\rho}-1)<72\rho\) on the stated polydisc. Its complete
coefficient estimate is stronger than a real pointwise gap.

## 3. Complete inverse, support weights and exact compensation

The finite-block construction has the actual history-coordinate count

\[
D_N=12(k+1)V_N+1.
\]

The final one counts the mass variable. The associated Cauchy factor
is less than two. The order of choosing the length cutoff, finite
power, coefficient radii and support exponent is noncircular. The
long remainder remains in the exact inverse series, and matrix products
join their full supports at their actual endpoints.

The same accretive homotopy supplies the complete scalar Pfaffian
logarithm with its original orientation and constant. No physical
Pfaffian is inverted on a singular history. The mandatory opposite
quadratic has both its finite global bound and a separately small
GOOD-domain coefficient bound.

During review I identified the support factor missing from the first
version of the GOOD resolvent condition. The corrected equation (27)
now includes \(e^{a(w_R+1)}\) on the potential and \(e^a\) on the
onsite mass. It is consequently a condition in the actual complete
weighted row norm. The resolvent doubles the inherited block-row
budget, giving the canonical mean bound
\(2\cdot3/64=3/32<1/8\). The all-compact gap alone was not used to
claim this mean contraction.

The direct history-link norm and a future stationary-composition norm
remain distinct. Counting tagged history sites separately can be paid
by the stated factor \(k+1\) in the support exponent. No one-layer
gauge-coordinate count is assigned to the whole history.

## 4. Exact source completion and charged integration

I checked the full normalized kernel and completion, including
\(c_L^{6V_c}\), the retained quadratic, the physical mixed source term,
the source-source contact and the entire shift

\[
\kappa_L\sqrt L\,GQ_{\rm history}^{\dagger}\chi
-GC^{-1}F^T\eta.
\]

The strong fine radius pays this whole shift and the analytic Gram
bound. It is not replaced on rough insertions by a smaller GOOD radius.
The prefactor bound includes the three possible root placements in
each matrix chain, the exact scalar normalization and the full
Pfaffian constant.

The inherited fermionic incidence count still uses twelve starting
Majorana coordinates per fine footprint site. All intermediate
fermions have already been integrated by the exact composed kernel.
The additional history gauge variables are retained in coefficient
and support bounds; their scalar integration is a separate input.

The complete tree and overlap bounds give

\[
F(\epsilon)\le\frac43A_f\epsilon,
\qquad \frac{2F(\epsilon)}a\le\frac16,
\qquad
G(F(\epsilon))\le\frac85A_f\epsilon\le\frac{u_0}5.
\]

Original compact cores and hard-test labels remain attached through
both support groupings. New covariance or source supports do not
enlarge the original strong-cut rank. The scalar charge condition is
stated for simultaneous compatible products, not as independence of
correlated histories. The finite reference and opposite-quadratic
costs are independent of the coupling; they do not pay an arbitrary
classical scalar cost divided by \(g^2\).

## 5. Independent exact replay and its limits

I read and independently executed
[verify_grouped_history_reference.py](../background/verify_grouped_history_reference.py).
Its certificate write was intercepted in memory. The generated text
was byte-identical to
[grouped_history_reference_certificate.json](../background/grouped_history_reference_certificate.json),
and no authored file was changed by the replay.

The verifier SHA256 is
`1678275f21d8ca47e9bffa2e10c4f452fdf796dfdff05e556ac6b1cfecc3fd3b`;
the matching certificate SHA256 is
`c9f090c73af992859b2253d350e40ee65ad76b7e38aaf7000ef0cff1dcdcad7f`.
Its declared exact checks include:

- The full thermal \(9^4\to3^4\to1^4\) history, 39,852 fundamental
  plaquettes, 6,561 grouped fine-site entries and the complete
  coisometry on twelve internal coordinates.
- 944,784 coordinate comparisons for the full Wilson action on all
  twelve constant spinor/color test directions. Eight charged zero
  directions are retained in the original physical grouped precision.
- 49,152 source-coefficient identities: all 4,096 masks of the complete
  twelve-coordinate local algebra for each of twelve parameter cases,
  including zero physical mass and its nonzero saturated coefficient.
- 538,083 complete cell positions for three group sizes and every
  labelled tree through seven vertices, comprising 18,248 trees.

The first field is flat with a nontrivial temporal holonomy. The
intermediate field is pure gauge but mismatched to it. The explicit
interlevel chord sum is 351. This is a full-operator singular-history
witness; no spinor/color coordinates are removed from its operator or
source algebra.

The local source replay is not enumeration of the exterior algebra on
the entire \(9^4\) lattice. The finite path/tree checks do not prove
the all-volume analytic gap or forest estimates; those conclusions
rest on the reviewed analytic proofs. The replay also establishes no
scalar history precision, generated-input membership, signed physical
denominator or critical trajectory.

## 6. The additional complete energy calculation

I separately read the final
[energy membership and failed-transfer note](../background/energy_membership_and_failed_transfers.md),
SHA256
`a1f59c00b8f024ab41e59f351adc75de2ebf3c6038fc74e68ebfd671f9f3dd55`.
Its coefficient estimate is proved directly in the coherent staircase
variables. The interlevel word is exactly the identity at zero fine
increment, at every complex coarse field, so its full constant and
linear terms vanish there.

For the complete ordered four-link word, two derivatives cost at most
\(3\cdot4^2e^{12\rho}\sum_e|v_e|^2\). Taylor's integral contributes
one half, giving \(24e^{12\rho}\). The six full Majorana monomials
then give 144, and the square-root coordinate moment gives
\(\sqrt{144}\cdot13=156\). The displayed moment also retains the
\(L^4\) support/root conversion, every potential template and the
whole connector length. These checks support the stated global
coarse-coefficient bound.

The note correctly does not call the Grassmann quadratic a member of
the scalar-only energy theorem. Its established use is the ordinary
finite global envelope in the complete charged Majorana forest.

The exact nonzero coarse coefficient
\([z^2](2-2\cos z)=1\) proves why a starting plaquette's full value
cannot obey a homogeneous fine-energy bound at a positive coarse
radius. The corrected example explicitly uses a plaquette with four
distinct links. A curved center also retains the stated nonzero
linear derivative.

During review I requested that the proposed additive shift not be
identified with an exact noncommutative group change. The final text
now labels its vector inequality as illustrative and retains the
actual multiplicative stationary composition as an unproved analytic
interface. No field map or stationary coefficient estimate is inferred
from that inequality. This additional note adds no finite-check claim
and proves no generated-input membership.

## 7. Milestone scope

The corrected proofs supply a usable full history fermion reference
and a complete charged-forest interface. Actual multilevel scalar
charges, stationary composition, incoming interaction bounds at the
strong fine radius, physical source/composite matching and terminal
normalization remain explicit obligations.

**No B08, C14 or C15 acceptance gate is closed by these results.
This review supports zero new points; the Wilson score remains 40.**
