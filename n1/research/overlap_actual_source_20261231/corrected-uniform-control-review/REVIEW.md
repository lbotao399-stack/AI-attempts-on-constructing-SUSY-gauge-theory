# Independent native-Dot audit: corrected uniform control and actual hierarchy

Operator Renko6626. Independent native Dot reviewer (same family, not
external human/cross-family acceptance). Owner PR #1639 Step17→18,
supporting Issue #1655. No Codex, remote writes, source proof edits,
or project scientific score changes.

## Verdict

**PASS, scoped conditional construction.** This is a genuine reduction
of the earlier source-regularity assumptions. Given the original
continuous canonical hierarchy S, positive a0, and actual
`UniformTranslatedProductBound (wordEval S)` on independently
translated physical boxes, the actual connected-corrected compact
source is separately complex linear and has the required local product
bounds and globally uniform translated product bounds. Those imply
the prior local compact-kernel construction and uniform localized
joint extension. Thus actualCorrectedHierarchy exists and is unique
by its compact tagged-product agreement; no independent corrected S',
linearity, compact-bound or global-bound premise. Full corrected
joint PSD then follows **if** original Gram PSD, the same actual
compact common source limits and finite physical diagonal/reflection
laws are supplied. Translation covariance similarly requires the
actual compact corrected coefficient covariance. Neither original
physical bound nor other physical source laws are proved here.
No full Step17/18 or SYM proof or score advancement asserted.

Pinned owner Target imported 3eae9ed00cd7d846fecfd394bc818743f6308a6a
(latest 967fa99dc901bf0d66349b641fde1156cf62364c docstring-only
difference previously verified). Exact source Translations
5f988c639db34254db83b538ce41e709b3d2a66e (physical (5)–(7), source
correction and limits), Limits 6cb1cb6755310124994ad9b99596bf95b2c66336
(§5, (11), original scalar-subtracted physical source), Reflection
beb174559c379ad9e4ffc9b8e89671e49aeee1ba. Earlier actual-log, subset,
joint-density, joint-source-realization and joint-uniform-control
reviewed independently. Actual owner Lean 4.32.0, mathlib
81a5d257c8e410db227a6665ed08f64fea08e997.

## 1. Side-16 carrier and finite-rank bounds

BoxWord means every *position's* letter independently admits side-16
physical box |x0μ−vμ|≤8 containing its tsupport. Empty word valid.
No bound on separations or simultaneous translation invariance.
BoxLetter translation changes centre to z+v using exact support
preimage, converse via −v. Under common translation actual label,
box shape and unweighted jet retained. For each exact signed positional
split, removed and kept qualify iff original qualifies: both directions,
not merely subset one way. Thus extension by zero outside this carrier
commutes with ordered convolution, positive powers, actual exp/log,
unit/subtraction and pullback. This is legitimate bookkeeping **not**
a physically asserted extension and (importantly) is not used to
postulate separate profile linearity of that restriction, which would
generally be false across the support condition. The actual full
coefficient family is used for multilinearity below.

Finite-rank maximum order and sum of constants run over actual finite
RankLabels (all ordered field-label arrays for 0≤k≤N), including
empty rank and repetitions. Prior actual Paper.Field finite type and
grade used. Nonnegativity makes sum dominate every rank/label constant;
jet order monotonicity promotes all individual seminorms to one order
m_N. Choose centre independently for each list position, reconstruct
the exact ordered labelList from w.get, no set semantics. This
establishes ProfileBound on restricted original Z over ranks <=N,
with constants chosen without reference to centres. Restriction off
carrier zero is bounded by nonnegative weight. The bound includes
all lower positional subwords, essential for cumulants. No optimisation
or controlled uniform-in-rank constant claimed; finite family can be
enormous but is genuinely finite.

## 2. Actual connected log, normalized cell mean, exact correction

Actual augmentation aug Z=Z−1: finite-rank product norm constant
C+1 from triangle inequality, exact unit case. The existing signed
positional convolution bound charges factor 2^N per multiplication,
so positive power n+1 bounded by [2^N(C+1)]^(n+1) times each
original letter's jet exactly once. Literal actualLog uses truncation
length(w) and sign (-1) with coefficient 1/(n+1) of magnitude ≤1.
Taking sum up to N yields
L_N(C)=sum_{n=0}^{N-1}[2^N(C+1)]^(n+1).
No illicit estimate of uncancelled scalar C_n in the microscopic
exponent: C here is a nonnegative *bound* constant for already
subtracted old Z. logConstant rank0=0. Restriction commutes with
log, so the bound on valid boxes is of the actual log coefficients.
Translations preserve box eligibility and exact jet weight.

Old hierarchy S has actual continuous linear joint distribution on
each fixed label array; `wordEval S` is exact tensor evaluation of
tagged product. Parameter x↦common translate of the joint Schwartz
profile is continuous by earlier verified translateTest_continuous,
so every translated old coefficient is continuous. The signed
finite positional log is a finite polynomial in these exact translated
coefficients via translatedLog. Restriction to compact closed
physical cell [0,a0]^4 is integrable, with no independent coefficient
integrability/covariance or old local-bound assumption. This yields
integrability for every actual word, not only BoxWord.

The meanLog bound invokes literal cellAverage_diff with g=0.
The pinned theorem proves volume(cell)=a0^4 for a0>0 and
exact normalizing factor ((a0:ℂ)^4)^-1, so operator norm cost ≤1
for bounded integrable functions; no missing fourth power or
dependence of constant on the cell's size. Since common translation
merely changes each original independently allowed centre,
actual log bound stable for all averaging x. D=mean K−K therefore
has uniform product bound 2 L_N(C). D([])=0 exactly from finite
rank log at empty list, independent of presumptions about Z([]).
Reused actual factorial exp bound (with rank-padding requiring D
empty zero) and true positional convolution lead to
M_N(C)=2^N * [sum_{n=0}^N(2^N·2L_N(C))^n] * C.
The resulting coefficient family is literal connectedCorrected
a0 (wordEval S), not average of whole source, not new independent E
or a source renamed corrected. Actual corrected uniform bound
has order rankOrder h k, nonnegative constant M_k(rankConstant h k)
for every ordered k family independently translated.
This genuinely transfers **from original** hU in Limits §5 to this
actual connected prescription. This establishes regularity, not
its physical identity to finite corrected source before the
existing compact common source laws.

## 3. Corrected slot multilinearity

Existing actual wordEval_profileLinear derives linearity of old
canonical S in each slot (fixed label and list rank, exact tensor).
Subtraction/unit, prior power_profileLinear, and finite signed
augmentation/log preserve separate complex linearity, no test-
dependent grade changes. Translation of one fixed slot is genuine
Schwartz complex CLM, with same label. Integral of pointwise
addition and scalar multiplication on the **actual** translated
log is justified by actual integrability above; fixed factor
a0^-4 multiplies the resulting integral. Thus meanLog, actual
connected D and exact conv(exp(D),Z) are separately complex
linear. This proof is on full actual coefficient functions,
not the zero restriction at BoxWord boundary, and uses no supplied
corrected ProfileLinear or uniform-continuous hierarchy S'.
Empty profile/zero profile and repeated label positions retained.

## 4. LocalFromUniform: arbitrary compact K from fixed translated boxes

This is the key noncircular source-local step: compact supports may
be much larger than the fixed side16 box, so neither old hU alone
at one single centre nor an unstated old arbitrary-K bound is used.

- Fix an arbitrary compact K⊂Configuration1 (true one-point tests).
  Choose global R bounding norm on K and one integer M≥R+2.
  Choose I=box 4 M. For any test f with tsupport f⊆K,
  if partitionBump_1(n,x) f(x)≠0, then x∈tsupport f⊆K,
  norm x≤R and prior actual Step16 partition bump theorem gives
  norm(x−translationCenter n)≤2. Prior radius_le_norm_add_margin
  implies radius(n)≤R+2≤M, so n∈I. This proves every omitted
  term zero for every x and for **all such f**, not only a given
  test. The original exact partition sum (compactTest_sum) and
  localize_apply yield f=∑_{n∈I} localOne n f pointwise/Schwartz
  equality, with I constant for K. Empty K trivial. No reliance on
  choosing active cells separately for each value of x or a
  test-dependent truncation used to set the eventual bound.
- `localOne_box` uses prior tsupport of actual localized one-point
  test within radius-two physical norm, hence each physical
  coordinate difference ≤2≤8. Correct independently chosen
  centre translationCenter(1,n)(0), norm map exact. Outer side16
  assumption adequate with slack. The original Step16 partition
  bump smooth through all orders and uniform jet B for all cells.
  Unweighted jet of localOne through m uses actual Leibniz
  estimate ∑_{i=0}^j binom(j,i) ||D^i bump|| ||D^{j−i} f||
  ≤2^j B jet_m(f)≤2^m B jet_m(f). Sup over 0≤j≤m yields one
  Q≥0 uniform across all n and profiles, no derivative scaling
  omission. Covers m=0 and zero profiles.
- For fixed k and all labels, use genuine physicalMulti F hF a
  on exact ordered slots, perform independent finite multilinear
  expansion with J=piFinset (fun _ : Fin k => I), i.e. every
  tuple of cell choices, **not** a common integer translate.
  Each expanded tuple meets BoxWord with centres independently
  selected at its corresponding partition cell. Applying same
  rankConstant h k and rankOrder h k, and individual derivative
  bounds, gives every term ≤C Q^k ∏j jet_m(f_j). Summing absolute
  values over all |J| (exact finite tuple count; effectively
  |I|^k) yields one bound constant depending only on fixed K, k
  and uniform supplier, not test support position inside K nor
  label list. Rank0 J singleton, Q^0=1 and true vacuum F([]).
  Nothing assumes factorization of F into independent one-point
  expectations: multilinear expansion of a general interacting
  source is sufficient.
- SourceLocalBounds required earlier allows each fixed labels/K
  its own constants/order; exact ordered word converted with
  List.ofFn_get and label-length equality, so this theorem
  supplies that property. No old arbitrary-K bound, no actual
  corrected local assumption and no false inference from local
  bounds to global uniformity: proof starts with genuine
  independent translated fixed-box bound (already transferred to
  corrected F) and derived actual multilinearity.

## 5. Constructed hierarchy, same vacuum, full joint PSD and covariance

`actualCorrectedLocalBounds` invokes local-from-uniform on the
actual corrected F with its proven multilinearity and uniform
bound. `actualCorrectedHierarchy` calls the previously constructed
uniformHierarchy on exact same F with those proofs. Prior
joint-uniform-control derives the uniform localized joint estimate,
then prior Step16 actual tempered extension of genuine compactKernel
yields Hierarchy. No new proof-irrelevant independent hF/hB/hU or S'
given from caller; the generated proofs are sufficient. Exact
compact tagged-product agreement follows uniformHierarchy_word for
all compactWord, preserving ordered physical labels. Uniqueness uses
earlier actual compact ProductDensity (unconditional in owner
Lean via Step16 Fourier reconstruction) and closed kernel
of difference of canonical CLMs. This does not assert arbitrary
noncompact bookkeeping coefficients F agree with its extension.
Vacuum proof uses real empty word exact identification, exponent unit
and actual positional convolution empty split; gives
S'(0,empty) = S(0,empty), NOT automatic unity without normalized old S.

`actualCorrectedHierarchy_PSD` requires the real original S Gram
PSD, same CompactAveragedZTwoStage(a0,wordEval S) record plus
finite physical D no-cross diagonal and conjugate reflection on
compact words. Invokes previously audited
correctedJointPSD_of_oldUniform with derived multilinearity and
local regularity, hence exact previous full arbitrary jointly smeared
strict-half receiver on the same constructed hierarchy. There is
no independent corrected PSD, product PSD, or full-joint equality
assumption in final theorem. The actual physical source
implementation remains a prerequisite; no circular positivity from
functional continuation alone. The final translation theorem
accepts genuine compact corrected product coefficient covariance
of exact F and uses compactWord_translate + exact compact matching
and previous compact-product density translation theorem to prove
full joint HierarchyTranslationInvariant. This is not a theorem
that those physical compact coefficients actually have covariance
with only old bound; hc explicitly required. Original Grid/
source and reflection finite laws not inferred from uniform estimates.

## Independent exact finite symbolic tests

`check_corrected_uniform.py` uses Fraction arithmetic and explicit
signed positional subset masks with label-dependent parity, repeated
positions, box-eligible/ineligible and zero tests. Old coefficient
model separately linear, independent finite weighted translation mean
plus exact polynomial monomial cell normalization across four axes
at several side lengths. Finite hats are a *pointwise surrogate* of
partition bumps and are not smooth; actual smooth derivative estimate
is Lean theorem. Finite product/source expansions use arbitrary
coupled weights over Cartesian coordinates, not source
factorization. Independent common finite index set for all test
profiles on bounded grid, separate support cells, product expansion;
exact finite combinatorial Leibniz costs.

Regressions passed: 1512 split/weight identities, 720 restriction-log
and correction identities, 1111 exact rank bounds, 720 correction
linearity identities, 387 word/polynomial mean cases, 18900
partition support/cost cells, 40 full multilinear partition sums,
36 Leibniz cost checks, 665 finite local-bound/4D partition tests.
Nine explicit mutated computations or scope guards distinguish
either-side rather than both-side support eligibility, ignoring
lower-rank constants, omitted normalization, common cell index
rather than independent slot choices, omitted active boundary cell,
omitted 2^m Leibniz factor, using |I| instead of |I|^k, forced
vacuum normalization, and mean whole-source rather than connected
coefficients. These are exact finite regressions/mutation
discriminators, not proofs of Schwartz topology or physical estimates.

## Final lock and independent replay

All seven locked modules rebuilt independently in fresh replay-oleans
under owner Lean 4.32.0 and previously independently rebuilt uniform/
realization/density imports. All 13 final source manifest entries
(including dependency-manifest bytes) matched, plus specified owner
Partition/LatticeWeight/Step16CompactBinding hashes, prior package
source locks and exact prior Fourier header-only rebound sources.
All seven reviewed source hashes compared unchanged after final author
lock. Expanded Audit.lean exactly **77 named declarations** matched
independent output, 75 standard-only (propext/Classical.choice/Quot.sound)
and 2 axiom-free, no sorryAx/additional axioms. Logs
dependency-verification.log, independent-replay.log, axiom-replay.log,
exact-regression.log preserve exact replay and finite test evidence.
The review manifest pins these and reviewed-source hashes, excludes
generated .oleans. No candidate proof or remote edits.
