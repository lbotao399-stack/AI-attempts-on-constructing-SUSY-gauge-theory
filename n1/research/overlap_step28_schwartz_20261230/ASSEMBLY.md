# The independent components and the common lattice diagonal

[The article's assembly paragraph](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/80ab28e09/paper/notes/target-assembly.tex)
uses 26 independent directions, two successive limits, and the physical
coupling $\beta=\zeta-2\kappa_{\rm corr}$. This note records the corresponding
proofs with the actual `Paper.latticeCorrelation` and the article target.
The comparison and uniform estimates are explicit inputs. All names below
are relative to `ChargeLimit.Coordinates` unless otherwise specified.

## Coordinate reduction, in both directions

[IndependentLabels](ChargeLimit/IndependentLabels.lean) counts 66 labels in
the target and 26 retained labels. Both bilinears are retained. The remaining
24 are $(i,j,\alpha)$ with $i<j$. Write $b(l)$ for `pick l` and $s(l)$ for
`orient l`. The orientation is $1$ on retained labels, $-1$ on reversed pairs
and $0$ on the diagonal. The choice of a placeholder for a zero coefficient
preserves parity. The time phase satisfies
$s(l)\tau(l)=s(l)\tau(b(l))$.

On every microscopic configuration the reversed plaquette is the inverse.
For $U\in SU(2)$ its inverse is its adjugate, hence
$\operatorname{tr}(\sigma_a U^{-1})=-\operatorname{tr}(\sigma_a U)$ for each
of the article's Pauli matrices. [PlaquetteReverse](ChargeLimit/PlaquetteReverse.lean)
proves the sign and the vanishing diagonal at every volume.
The subtracted $6$ in each bilinear is unchanged.

For an arbitrary complex matrix $Z$ in the full coordinates define

$$
 (\operatorname{contract} Z)_{ab}=\sum_{m:b(m)=b} Z_{am}s(m).
$$

For a matrix $W$ on the independent labels, $(\operatorname{expand}W)_{lm}$
is $s(l)W_{b(l),m}$ on retained columns and zero on all other columns.
[Renormalization](ChargeLimit/Renormalization.lean) proves that contraction
after expansion is the identity and that grading passes in both directions.
For any ordered or unordered labels, any test, and any regulator,

$$
 A_{\operatorname{expand}(\operatorname{contract} Z)}(\ell,f)=
  \left(\prod_i s(\ell_i)\right) A_Z(b\circ\ell,f).
$$

[ReducedCorrelation](ChargeLimit/ReducedCorrelation.lean) proves this equality
inside the original signed normalization. On independent output labels it
gives exact equality to the original correlation. Redundant **output** rows
of a general $Z$ can change under this operation.

For each Wightman sector, [ReducedBoundary](ChargeLimit/ReducedBoundary.lean)
first proves the analogous relation for all product words on the common
domain. [LabelRelation](ChargeLimit/LabelRelation.lean) upgrades it to arbitrary
ordered joint tests by uniqueness of the momentum functional, tracking
the time phase even when the coefficient vanishes.
[IndependentReadings](ChargeLimit/IndependentReadings.lean) transfers absolute
integrability and limits through the sector average.

The resulting [independent_criterion](ChargeLimit/IndependentConstruction.lean)
is an **equivalence** with `Paper.SuperYangMills`. In the scalar moment
criterion the renormalization matrices can be $26\times26$, and all signed
sample bounds, sample limits and absolute mean tests can be restricted to the
retained labels. This result still uses all orders. It changes neither the
sector moment axioms nor the vacuum or interaction requirements.

## Two limits, one physical sequence

Let $x=(i,j)$ index the two stages of a [Grid](ChargeLimit/StageGrid.lean).
All entries have one common cutoff. The first index removes the physical
period, and the second refines the lattice at fixed outer index. For
sufficiently large $i$ suppose that as $j\to\infty$,

* $a_{ij}\to0$, $N_{ij}a_{ij}\to d_i$ and $\zeta_{ij}\to\infty$,
* the positivity of the spacing, grading and the bare coupling relation
  $\beta_{ij}=\zeta_{ij}-2\kappa$ hold eventually.

Assume $d_i\to\infty$. All comparisons evaluate the original Wilson
expectation with $\beta_{ij}$. The corrected coefficient occurs only
in the scaling argument. Each independent sample first tends to its
fixed-period reading and those readings tend to the final table. Each
panel has one finite test bound uniform on its samples for large $i$
and then large $j$. The inner threshold may depend on $i$.

[FixedPeriod](ChargeLimit/FixedPeriod.lean) passes these limits to the
curried filter. [NestedDiagonal](ChargeLimit/NestedDiagonal.lean) selects
a single sequence $(i_n,j_n)$ with **both indices strictly increasing**.
Only the requirements to be preserved need a countably generated filter.
The proof forms one coarser filter from the scalar limits and a countable
intersection of requirements for the bounds. It chooses a converging
sequence there, removes an initial segment and takes increasing
subsequences. It makes no claim to realize every eventually true predicate
of the curried filter on one sequence. [StageSelection](ChargeLimit/StageSelection.lean)
then handles each remaining finite prefix by pointwise boundedness.
Labels, fields and all couplings are taken from the same array entry.

The conclusions have three useful forms.

* `Grid.FixedPeriods.signed` gives the full ordered signed limits to a
  specified Wightman law, assuming absolute sample bounds.
* [Grid.Selected.aggregate](ChargeLimit/SelectedLaw.lean) needs a regular
  table with `LawTests`. It derives a law and the required absolute bounds.
* [Grid.FixedPeriods.construct and charged](ChargeLimit/StageConstruction.lean)
  give `Paper.SuperYangMills` with the separated tests and respectively
  the finite Ward fits or the common-coefficient Ward norms. In the latter
  theorem spectrum follows from the Ward tests. When changing the table
  in `SeparatedSD`, the double test is used only for sufficiently large
  separation, where it lies in the strict time chamber.

These are conditional implications from estimates and identities on the
same data. They do not establish the two successive limits, a uniform
panel bound, the Ward estimates or the separated comparison for the
interacting microscopic model.
