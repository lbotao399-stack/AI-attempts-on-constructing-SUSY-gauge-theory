# Independent native review — actual Step19 bounded resolvent and heat functional calculus

Human operator Renko6626; independent native Dot reviewer of another
native Dot agent's proof (same model family, not cross-family or external
human acceptance). Work extends the adopted #2107/#2091 canonical
physical compact OS reconstruction and the separately reviewed Step19
generator. No Codex process, remote writes, candidate edits, or score changes.

## Exact claim and mathematical verdict

**PASS (scoped proof, not entire Step19).** Given the SAME actual
reconstructed Euclidean semigroup F and earlier explicitly supplied physical
source hypotheses, the existing unbounded, positive selfadjoint generator
H is tied to the actual bounded CFC resolvent R=(H+I)⁻¹ by a two-sided
domain graph; R is injective, has dense range equal to dom H, and its real
spectrum lies in [0,1]. For every actual t>0, E(t) is the continuous
functional calculus of R with the heat profile exp(t(1-r⁻¹)) on r>0,
extended by 0 at r=0. No auxiliary Hilbert or candidate energy postulated.
No spectral gap or invertibility of E(1) or R required. Does not use or
claim real-time unitary translations, spectrum cone, boost covariance,
physical source supplier existence, or complete owner Step19.

## Pins and dependencies

Owner #1639 exact source f47e06da7d664de3d56de25e3818814b3c7faccb,
paper/main.tex blob 860dfdac0be622c520ea61063cb178e7ee117427 says
Step19(a) unitary translations with energy P0≥0, (b) spectrum in forward
cone and (c) Poincaré group; hence this result is a useful subpiece but
not a proof of the whole criterion (also not yet the entire (a)).

Adopted main 01a6a06991cdd06a54de250f7fea00e4fda47581, actual
CanonicalOSFlow Git blob 3d536b67da58e70273c989d2bb30b7ad35de434f and
PhysicalCompactReconstruction 6d586a545feead4809c1f1c69eeee727f3fe86fa
verified in source tree and cmp actual local files. Generator lock
verified 13/13; matches previous independently compiled five modules,
not author-produced generator oleans. In particular:
- GeneratorDomain 4ace69853c4f6e8704d67efedc0385743035060922d41ce8fbeab850a0cc28db
- SelfAdjointGenerator dcf67a59be60134b9f4bfa064bc62ba8cf52e29b8a026430faa877a7e8a479e2
- CanonicalOSFlow SHA 947c9736467905b41c20c81cf138d5ac79434d4f0598ebda513f798e723af341.

Lean4.32.0, Mathlib exact pin 81a5d257c8e410db227a6665ed08f64fea08e997.
Six missing CFC-related leaves matched directly against that Git revision
and the author's SHA list:
Mathlib/Analysis/InnerProductSpace/Positive.lean blob db2e667423e284cb47a67b08b727dbf2d36e5b68;
Mathlib/Analysis/CStarAlgebra/ContinuousLinearMap.lean cdd6f5eb733e6e51285dcc44468f1b535112ef60;
Mathlib/Analysis/InnerProductSpace/StarOrder.lean 94f4bd0d837e4e406a33196bc8075e8a4c7d5dc1;
Mathlib/MeasureTheory/SpecificCodomains/ContinuousMap.lean 3f7e457ac04f41b77375b1f833d3604f9de615cb;
Mathlib/MeasureTheory/SpecificCodomains/ContinuousMapZero.lean 0913017e1daaad4725f10e9b2708bec410d136c8;
Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Integral.lean f0b36c1bf86346c8216706dc5357f144a6379e24.
Rebuild in isolated review overlay, using original immutable cached
Mathlib and review's previously compiled two LinearPMap leaves.
No header changes or whole Mathlib rebuild. All symlinks and binaries
are transient, not archive payload.

## 1. E(t) is the power of its own E(1), not an independently postulated spectrum

SpectralPower proves time_nonneg from E(t)=E(t/2)^*E(t/2) using
actual semigroup multiplication and adjoint, no assumed root or
negative-time operator. Actual contraction gives spectral upper bound
1 via the real CFC isometric spectrum norm. Natural powers from
semigroup law, and positive denominator n in rational t=m/n give
E(m/n)^n=E(1)^m. Taking nonnegative real CFC power 1/n legitimately
uses rpow_rpow_of_exponent_nonneg on positive semidefinite operators;
no algebraic choice of sign of root and no inverse of E(1).
Rational numerator zero is permitted.

For t>0, powProfile joint continuity holds on the fixed compact real
spectrum of E(1) and strictly positive time, including spectral r=0.
ContinuousMap compact topology and cfcL imply operator norm
continuity for the powers on positive times; after evaluation at a
fixed vector, rational approximation has the SAME limit as the
actual vectorwise strongly continuous F.E. Uniqueness in S.H proves
operator equality. This is not an assumption of norm continuity for
the original F at time zero. At t=0 explicitly use F.time_zero
and CFC.rpow_zero=1. The separate spectral heat profile with
value zero at r=0 is never used at time zero.

## 2. Correct scalar profiles and literal vector integral

SpectralProfiles sets g(x)=1/(1-log x) on x>0 and g(0)=0.
For x∈[0,1], 1-log x≥1, so g∈[0,1].
At x=0 continuity via log x→−∞ from right and inverse→0.
Heat profile f_t(r)=exp(t*(1-r⁻¹)) for r>0 and 0 at r=0
continuous for t>0: exponent→−∞ at zero. Composition f_t(g(x))=x^t
uses correct negative generator sign; at x=0 both zero for t>0.
Edge b(x)=1−e^-1 x. Independent endpoint x=0 integral is zero on
(0,1] since exponent t is strictly positive; not substituting log 0
or assuming x positive across entire spectrum.
For x>0, ∫_(0,1] e^-t x^t dt = ∫_0^1 exp((log x−1)t) dt
= (1−e^-1 x)/(1−log x) = g(x)b(x);
FTC denominator nonzero from log x≤0. No spurious factor or sign.

ActualResolvent defines weightedScalar(t,x)=e^-t x^t. It proves joint
continuity on (0,1]×spectrum, and uniform bound 1 from t>0,
x∈[0,1]. This supports genuine Mathlib cfc_setIntegral over Ioc 0 1,
whose finite-measure domination handles endpoint zero without
requiring joint continuity at (0,0). The bounded operator integrand
is integrable on Ioc by the same CFC theorem; evaluation CLM commutes
with that Bochner integral. Extensionality and weightedScalar_cfc
show exactly the prior vector average A=∫_0^1 e^-t E(t) dt;
not silently replacing a strong integral by a norm-continuous
integrand on closed [0,1]. IntervalIntegral.integral_of_le handles
the matching positive orientation and Ioc. Edge scalar calculus
matches literal B=I−e^-1 E(1) via cfc_sub and scalar mult identities.

## 3. Resolvent graph and same generator domain

The actual R=cfc g(E(1)) obeys R B=A by the just-proved scalar
integral identity, CFC product and pointwise equality restricted
to the actual spectrum. Earlier selfadjoint generator had
domain=ran A, domainEquiv sends z↦A z, H(A z)=B z−A z;
B is already a bounded unit from ||e^-1 E(1)||<1.
For any y, obtain z with B z=y by earlier surjectivity, then
R y=A z lies in exact H domain and H(Ry)+Ry=Bz=y.
Conversely x in H domain is A z for SOME z (not arbitrary x in S.H);
R(Hx+x)=R B z=A z=x. These prove domain image equality, injectivity
of R from right inverse, dense range by actual domain density.
No use of inverse of A on all of S.H, no claim that R is bounded
below, no exclusion of 0 from its spectrum. Spectrum mapping on
real CFC gives subset of [0,1] from scalar g and actual E(1).

Finally spectral composition cfc f_t(R)=cfc(f_t∘g)(E(1))
requires continuity of f_t on the IMAGE of actual spectrum and of
g on actual spectrum, both proved; identity =E(1)^t=actual E(t).
Lean restricts t>0, essential. At t=0 the defined heat profile is
not continuous at 0 in general; do not use that CFC expression as
an identity for t=0. If a future real-time extension uses phase at
r=0, must handle discontinuity by weighted profiles and use dense
range to transfer—not an unweighted continuous scalar function on
[0,1].

All F are the previously typed TranslationFlow S P on S.H. In the
actual physical specialization, S=canonical completion of corrected
hierarchy S', actual reflected kernel and old hpos, P=actual
physicalTranslationRegularity. No new input needed for this spectral
piece beyond prior F. Earlier physical source correction hA/hid,
original finite-to-continuum comparison, strict compact RP,
normalization, hierarchy translation and orbit bound remain explicit
premises of that construction. The actual normalized vacuum carries
over (already fixed by F.E and HΩ=0), not a new spectral premise.
This packet does not formally identify the full Minkowski P0 or
construct real-time U(t), joint spectral measure or Lorentz boosts.

## 4. Exact independent sanity checks and boundary adversary

check_spectral_review.py uses formal z=exp(-1/6), a fixed rational
nontrivial orthogonal change of basis, and 27 integer spectral triples.
Original weighted average A and edge B are independently evaluated;
tests are exact symbolic matrix equalities, not a fitted floating
numerical diagonalization. Counts: 216 average/graph equalities,
216 rational-power, 216 heat-composition, 216 time-semigroup, and
8 endpoint path exact rational checks. Seven variants rejected:
dropping edge in A, omitting e^-1 edge weight, wrong edge sign,
wrong generator sign, inverse exponent sign, replacing weighted
average by unweighted, swapping rational root numerator and denominator.
These are sign/arithmetic checks, never substitutes for operator proof.

Infinite-dimensional scope guard: H e_n=n e_n on ℓ² gives
R e_n=(n+1)^-1 e_n, dense injective R but spectral 0. For t_n=1/n,
norm ||E(t_n)e_n−e_n||=1−e^-1; hence no norm continuity of E at 0,
despite vectorwise strong continuity (dominated square summation).
As t_n→0, r_n=(n+1)^-1→0 but t_n(1−1/r_n)=-1 exactly.
This confirms why proof separates t=0 and avoids joint endpoint.
The finite arithmetic check does not pretend to verify infinite spectral
topology; analytic example supplies the actual scope discriminator.

## 5. Strict independent replay and exact lock

**Final result:** all six exact pinned Mathlib leaves and all three
reviewed spectral modules rebuilt independently in review-only overlay
with Lean -j1 --trust=0 -DwarningAsError=true. EXIT0 for each.
Reused previous independently compiled generator modules (review
source hash list matches author), not spectral author oleans.
Expanded Audit.lean reports all 36 distinct public declarations,
all 36 standard axiom sets contained in {propext, Classical.choice,
Quot.sound}, 0 sorryAx and 0 diagnostics. The audit-name set equals
the full source declarations exactly (not just matching a count).

Exact source lock SHA256, verified both before and after replay:
- SpectralPower.lean c40a8eb7bd9a936c129fc8d7b0e8a403c953a77cfd4ad231e726cd5d7ad7f1d6
- SpectralProfiles.lean ab00a110268bdd5311cae66a5f429e2cee80f47ea5b47490ccaf47a30876436b
- ActualResolvent.lean 0a99dc394609e0db35a3228d7deea7a637bcc5423942787f8c0d806d952300ea
- Audit.lean 00add44a89a2166f578ea822a9e641541fcf8cff0dfd7acf028544fa6d2f78aa
All thirteen author manifest entries verify; no authored source amended.
Separate mathlib-independent-replay.log, independent-replay.log,
axiom-replay.log, dependency-verification.log and exact-regression.log
are retained. Independent replay command script records precise path
and strict settings. The initially parallel reviewer module jobs
were intentionally interrupted to relieve heavy cloud contention
(see resource-diagnostic.log); sequential module replay then finished
successfully, no proof failure or alteration.

Scope strictly these three modules; no later phase or real-time module
reviewed in this report. PASS for exact conditional actual bounded
resolvent and heat flow result; no entire Step19 score.
