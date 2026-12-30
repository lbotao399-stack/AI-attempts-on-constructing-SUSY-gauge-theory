# Independent native-Dot audit: Step19 weighted real-time unitary group

Operator Renko6626. Independent same-model-family native Dot reviewer,
not cross-family scientific acceptance or external human review.
No Codex, remote writes, changes to authored candidates, or score changes.
Extends independently reviewed Step19 generator and bounded spectral
resolvent/heat-flow on adopted #2107/#2091 physical compact OS Hilbert.

**Scoped mathematical verdict: PASS.** Genuine all-real-parameter strongly
continuous unitary time group on the SAME S.H and literal R=(H+I)⁻¹
of the existing positive selfadjoint H. The weighted dense-range definition
is sound even if R's spectrum contains 0. Original Euclidean flow and
transverse group commute with constructed time group. Does not yet prove
that the full strong derivative domain equals dom H with derivative +iH;
this requires separate subsequent proof. No P0/forward cone/Poincaré,
joint spectrum, Minkowski fields, SUSY charge or Step19 closure.

## Source and dependency pins

Owner #1639 f47e06da7d664de3d56de25e3818814b3c7faccb,
paper/main.tex blob 860dfdac0be622c520ea61063cb178e7ee117427,
Step19(a) requests Hilbert/vacuum/unitary translations with P0≥0,
Step19(b)/(c) forward cone/Poincaré. Scope review distinguishes this
strongly continuous time group construction from the full criterion.

Adopted main 01a6a06991cdd06a54de250f7fea00e4fda47581 with exact
CanonicalOSFlow blob 3d536b67da58e70273c989d2bb30b7ad35de434f,
PhysicalCompactReconstruction blob 6d586a545feead4809c1f1c69eeee727f3fe86fa,
both cmp exact already-reviewed source. Prior author's 13-file
generator lock, 13-file spectral lock, and both independent review
manifests all pass. Reuse ONLY previous independent generator and
spectral review oleans and their isolated pinned Mathlib overlay;
no author current phase oleans reused. Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997,
Lean 4.32.0. Extra imported modules already present in exact cached build;
source files compared byte-for-byte to Mathlib revision:
- Mathlib/Analysis/Normed/Operator/Extend.lean blob 69a0fdf95e9e18deb6a408bbdb496bd226fe0efb
- Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Commute.lean blob 14eb52c7561fd52df0c9763070d00cda8889a6f0
- Mathlib/Analysis/Complex/Trigonometric.lean blob 3d37f9aa071a00ec1837ddb8084275676bb30ea2.
No new Mathlib rebuild necessary, no modifications to upstream source/cache.
Author exact source lock:
WeightedPhase.lean 071b2e0c40d166ac07a07861ba4985654a3076bf14378816e4436ae676073830
RealTimeGroup.lean aae76ac478be9dfeb6484f2e61f01cb913cbb6cadda3107d8e7c034efe14325b
Audit.lean 966d883dd24c3074c384d09d8a7ec55684a4cebe2a506538709394476bb91868.

## 1. Weighted phase calculus on actual R

R is the same bounded operator constructed as g(E(1)) in ActualResolvent;
its previous precise inverse domain graph is used later, not a newly
postulated independent spectral representation. The CFC predicate of
g(E(1)) gives selfadjoint R. Complex spectrum of real selfadjoint R
consists of real points; real spectrum restriction transfers [0,1] to
complex real parts using exact Mathlib spectrumRestricts. Thus if
z is a nonzero complex spectral point, re(z)≠0; no hidden gap.

Define phase(t,z)=z exp(i t(re(z)^−1−1)). Correct weighting and sign:
formally with r=(1+h)^−1, exponent is +i t h and weight r.
Norm is exactly |z| for ALL z and t, regardless of phase of z;
at z=0 value is exactly 0; continuity follows from norm identity
as z→0, uniformly in t. For nonzero spectrum points re(z)≠0,
ordinary composition continuity applies. There is no claim of
continuity at non-spectral purely imaginary nonzero z; no issue
since CFC requires continuity only on actual spectrum.
The unweighted exp(i t(r⁻¹−1)) is not passed to CFC at all.

Scalar product law phase(s,z)phase(t,z)=z phase(s+t,z);
phase(0,z)=z; conjugate phase*phase=|z|²=z² on real spectrum.
Exact complex-valued CFC multiplication, id, star, and normal
selfadjoint commuting rules therefore yield
X0=R, Xs Xt=R X(s+t), Xt R=R Xt, Xt* Xt=R².
The norm of Xt y equals norm of R y by exact adjoint-right
inner product/norm identity and selfadjointness of R.
No per-eigenvector choice of phase, spurious inverses,
assumption of R surjectivity, or Borel calculus.

## 2. Dense extension, group law and adjoints

realTime(t) is literally Mathlib LinearMap.extendOfNorm applied
to X_t.toLinearMap with densifying map R.toLinearMap.
The exact extension lemma uses dense range R and estimate
||Xt y||≤1·||Ry||, proved by equality. This already also
eliminates ambiguity of preimages (R in fact is injective).
Thus U_t(R y)=Xt y on the same carrier, linear bounded extension
to whole S.H. By continuity, norm equality of U_t extends
from dense ran R to every vector. U0=I follows on ran R
from X0=R, then continuity/density. Ran R² dense by composition
of dense-range maps with continuous R; no claim ran R or ran R²
is whole space. On R²y:
U_s U_t R² y = U_s Xt R y = U_s R Xt y = Xs Xt y
= R X(s+t) y = X(s+t) R y = U(s+t) R² y.
Closed equality and density prove U(s+t)=U_s U_t everywhere.
Negative times are real parameters, not a formal inverse by
assumption. U(-t) U(t)=I=U(t) U(-t) follows from additive law,
norm equality implies U_t* U_t=I by actual Mathlib operator formula,
so adjoint U_t*=U(-t); both identities give Mathlib membership
in unitary group. No extra positivity or norm-continuity postulate.

## 3. Strong continuity, not operator-norm continuity of realTime

Weighted profiles jointly continuous on ℝ×actual compact spectrum.
At (t,0), norm of phase(s,z) equals |z| independently of s;
at z≠0 spectrum point ordinary continuity as above.
ContinuousMap compact-domain topology and cfcL now imply
operator-norm continuity of X_t (the weighted operator).
For fixed arbitrary x in S.H, arbitrary ε>0, choose R y
within ε/3 of x using actual dense range. Continuity of X_t y
ensures its variation at nearby t is <ε/3. Norm isometries
U_t on whole space keep both approximation errors <ε/3,
so triangle inequality gives strong continuity of U_t x
at every real t. This is the correct topology even if H
unbounded. No unjustified norm limit of U_t on all vectors
or uniform inverse of R.

Boundary sanity check: on ℓ², H e_n=n e_n, R e_n=(n+1)⁻¹ e_n.
R injective dense, 0 belongs to spectrum. For t_n=π/n,
||U_tn e_n−e_n||=2, so U_t not norm continuous at t=0.
Yet X_tn differs from X0 on e_n by norm 2/(n+1)→0,
and the naked phase at (t_n,r_n) is −1 rather than +1.
This explains necessity of weighted zero extension and
strong (rather than norm) continuity, not a counterexample
to the candidate.

## 4. Same Euclidean and transverse covariance

U_t commutes with R: check equality via XtR=RXt on ran R
and extend by closed equality. Transverse V(v)=the very
same F.U(v), not a newly selected representation. For any y,
x=R y satisfies exact H domain and Hx+x=y by prior right
graph identity. Earlier generator_space_domain gives z with
z=V(v)x, Hz=V(v)Hx, hence Hz+z=V(v)y in that same domain.
Left graph identity gives R V(v)y=V(v)R y; no assumption
of this commutation. Since R selfadjoint normal,
complex CFC phase commutes with V(v) by exact library lemma.
U_t V(v) and V(v) U_t agree on ran R, hence everywhere.
E(t) uses previous exact heat_resolvent for t>0, real CFC
commutation with R, and E(0)=I separately. This preserves
both actual bounded Euclidean flow and spatial translations.

The scalar profile suggests +iH as infinitesimal generator, but
this packet has no derivative theorem and no theorem identifying
the whole domain of real-time infinitesimal generator.
Do NOT credit P0≥0 until that actual identification is formalized.
Prior H is nonnegative and vacuum is fixed by actual H/E; this
packet does not separately package unitary vacuum fixation.
Similarly no joint spectral measure or Minkowski field/analytic
continuation. Remaining physical source suppliers (source correction,
reflection positivity, normalization and comparison, actual hierarchy
translation, orbit bound) remain explicit upstream assumptions,
not manufactured by this operator result.

## 5. Exact independent algebra checks

check_phase_review.py uses exact Laurent polynomial variables for
unit-circle phases (formal u,v, conjugates u⁻¹,v⁻¹) and real 
formal Euclidean base z. Twenty-seven finite spectral triples rotated
by fixed nontrivial rational orthogonal matrix; explicit tests
135 weighted star law, 270 weighted range/commutation, 405 unitarity,
675 weighted product, 675 dense-ran-R² group precursor, 280
spatial/Euclidean commutation (including genuinely nondiagonal
transverse mixing within repeated energy subspace), and 8 exact
boundary path identities. Total 2448; eight deliberate wrong
variants rejected (omitted/duplicated weighting, lost R in
weighted multiplication, wrong phase sign, missing −1 energy
shift, transpose instead of adjoint, using positive rather than
negative inverse time, mixing distinct-energy transverse blocks).
These finite tests corroborate algebra and sign but not analytic
extension conditions. Infinite-dimensional scope guard in §3 is
the distinct mathematical check.

## 6. Independent exact strict replay

Both WeightedPhase and RealTimeGroup freshly independently
compiled sequentially in review-only path using immutable once
independently compiled spectral/generator dependencies.
Lean -j1 --trust=0 -DwarningAsError=true, EXIT0 for both.
Expanded audit includes exactly 33 distinct public declarations,
the name set equal to source theorem/def set including simp
lemmas (not merely equal count). All 33 standard-only axiom sets,
no sorryAx, no diagnostics. Author 7-file manifest reverified before
and after replay. No new library sources built or modified.
Actual source/dependency verification, independent-replay.log,
axiom-replay.log, exact-regression.log, reviewed-source-sha256.txt
and reproducible command script retained.
No transient generated oleans in review archive.

**PASS exactly this locked conditional unitary-group packet.**
No generator derivative or subsequent FTC packet reviewed here.
