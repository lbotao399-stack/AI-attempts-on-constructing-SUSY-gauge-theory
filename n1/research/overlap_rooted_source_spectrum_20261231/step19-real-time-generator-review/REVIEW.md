# Independent native-Dot audit — actual Step19 real-time generator domain

Human operator Renko6626. Independent native same-model-family reviewer,
not external human/cross-family scientific acceptance. No Codex,
remote writes, authored proof edits, or score changes. Extends the
three separately locked/independently compiled packets for actual
Euclidean selfadjoint generator, bounded resolvent/heat calculus, and
real-time weighted unitary flow on adopted #2107/#2091 canonical OS
Hilbert S.H.

**PASS, exact conditional mathematical result.** Actual real-time
unitary group has two-sided strong derivative +iH at zero on the
entire prior actual LinearPMap generator domain and no larger
domain. The same H commutes on its domain with time group, and all
vectors fixed by actual Euclidean flow (including actual normalized
vacuum under prior reconstruction inputs) are fixed by real time.
No Stone theorem/group hypothesis, spectral gap, differentiability
core assumption, auxiliary Hilbert, alternate generator, naked
discontinuous CFC phase, or circular real-time derivative assumption.
No joint energy-momentum spectrum/forward cone, Minkowski local fields
or analytic continuation, Lorentz/Poincaré or SUSY charge claim.
This supplies the previously missing time-generator identification;
explicit combined space-time representation packaging and actual
physical specialization should be kept distinct from this packet.

## 1. Exact pins

Owner #1639 f47e06da7d664de3d56de25e3818814b3c7faccb,
paper/main.tex blob 860dfdac0be622c520ea61063cb178e7ee117427.
Step19(a) is Hilbert/vacuum/unitary translations with P0≥0, (b) cone,
(c) Poincaré. This result addresses the real-time energy operator
within (a), not (b)/(c) or the entire milestone.

Adopted main 01a6a06991cdd06a54de250f7fea00e4fda47581:
CanonicalOSFlow blob 3d536b67da58e70273c989d2bb30b7ad35de434f,
PhysicalCompactReconstruction blob 6d586a545feead4809c1f1c69eeee727f3fe86fa,
cmp source exact. The prior generator 13-file, spectral 13-file,
real-time group 7-file manifests and independent review manifests
all verify; new independent replay uses previous independent oleans,
not author new modules, and previous independent Mathlib overlay.
Owner Lean4.32.0, Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997.
Now directly imported Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean
blob 65e0c15f2921a9dfd6bea14c06d2b46699dccc2a and prior
FundThmCalculus.lean blob 4faffca6cfa62f5a37dfcddfff222fca6d58fdef,
exact pinned source cmp. No new library builds needed.

Current exact lock (all 7 files verified):
PhaseFTC.lean 70c1258550382e2545116030a892a7c7f4d1488f24db27979f0439a5521b8a83;
RealTimeDomain.lean eff8a2d74cdb884767050e9676baaa3d10872e83dcfecdc852571698d3a53f98;
Audit.lean 1b10b38aab861e260906097074429112330e8ec3e906aef0453a04559d974053.

## 2. Weighted complex scalar FTC and valid spectral zero

For real spectral z, phase(t,z)=z exp(i t(re(z)⁻¹−1)).
Derivative of z phase(t,z) is i(1−z) phase(t,z):
at z=0 both sides literally zero; at real z≠0, re(z)≠0,
product identity z(re(z)⁻¹−1)=1−z is valid and formalized.
Differentiation is genuine real-parameter complex HasDerivAt,
using Complex.ofRealCLM and complex exponential derivative;
the frontweight is squared in the differentiated expression,
and one weight remains in derivative. No making an unweighted
phase continuous at 0.

Scalar derivative continuous in t for fixed spectral z. Applying
Mathlib intervalIntegral.integral_eq_sub_of_hasDerivAt on real
oriented interval 0..t for arbitrary t gives
z(phase(t,z)−z)=i(1−z)∫_0^t phase(s,z) ds. This includes t=0,
negative t (integral reverses orientation), and r=1 zero-energy
mode (1−r)=0. No under-the-hood t≥0 filter.
Use phase_zero_time and complex constant factors exactly.

## 3. Actual CFC transport, no invalid norm continuity of U(t)

phaseProfile(t) is bundled continuous function on compact complex
spectrum of the same actual bounded selfadjoint R. Prior proof of
norm continuity of this WEIGHTED profile for all t gives genuine
Bochner interval integrability. For spectral z, ContinuousMap.evalCLM
commutes with oriented interval integral. Extensionality of
continuous maps lifts scalar identity to algebra of continuous
functions on actual spectrum:
id*(phase_t−id)=i • [(1−id)*(∫ phase_s ds)].
Apply actual complex cfcHom (continuous linear map cfcL is the
same CFC) respecting multiplication, subtraction, identity,
complex smul; cfcL commutes with oriented Bochner integral on
all 0..t. Exactly get
R(X_t−R)=i • [(I−R)*(∫ X_s ds)].
This is a bounded-operator identity on S.H. Only weighted X_t
and phase profiles assert operator-norm continuity. U(t) itself
is used through strong orbit continuity only.

## 4. Cancellation and full two-sided derivative on ran R

Prior genuine U_t on S.H has U_t R y=X_t y for all y,
R U_t=U_t R, R X_t=X_t R; R inj. Apply R to intended equality,
use map_sub/map_smul, evaluate above operator identity at y.
For every real s,
R U_s(y−R y)=U_s R(y−R y)
= X_s y−X_s R y = X_s y−R X_s y.
Since U_s is strongly continuous for each vector, its orbit
s↦U_s(y−R y) is integrable on signed finite interval;
the bounded linear R commutes with vector integral. Similarly
evaluate operator integral with continuous map and commute R
with X_s y orbit integral. This produces exactly the R image
of the left-hand-side expression; equality permits cancellation
by injective R only. Not asserting onto/bounded inverse of R.
The resulting vector primitive identity is
U_t(R y)−R y=i •∫_0^t U_s(y−R y) ds
for ALL y∈S.H and t∈ℝ. Because integrand continuous, Mathlib
intervalIntegral.integral_hasDerivAt_right yields ordinary
HasDerivAt at 0 of upper-endpoint integral, not a one-sided
derivative (word 'right' refers to the moving right endpoint).
After U_0=I, derivative equals i • (y−R y).
No domain approximation or evaluation at a fictitious eigenbasis.

For x in exact generator F.domain, choose y=Hx+x using previous
resolvent_left_inverse R y=x; derivative at zero is i(y−x)=iHx.
Thus every vector in full dom H, not just ran R² or an arbitrary
core, is in strong derivative domain.

## 5. Reverse inclusion, covariance and vacuum

Suppose arbitrary x has strong two-sided derivative v at zero.
Apply bounded R restricted to real scalars to the derivative:
R U_t x=U_t R x by prior commutation, hence derivative Rv.
The already-proved range derivative on R x is i(x−R x).
Uniqueness of HasDerivAt gives Rv=i(x−R x).
Complex-linearity and i²=−1 give
R(x−i v)=R x−i Rv = x.
Previous exact right inverse graph now supplies y in prior actual
H domain with y=x and H y+y=x−i v, whence H y=−i v
and v=i H y. Domain equivalence is exact both ways for arbitrary
vector; backward step does not assume x already in domain.
No use of the desired generator equality to obtain domain.

For x∈dom H set z=Hx+x. Then R U_t z=U_t R z=U_t x,
so right graph proves U_t x∈dom H, and H(U_t x)+U_t x
=U_t z=U_t Hx+U_t x; cancel to obtain domain covariance.
For any v fixed by all actual E(t) with t≥0, prior
fixed_vector_generator_zero gives v∈dom H and Hv=0.
Left graph gives R v=v. Put y=v into range primitive
identity: integrand U_s(v−R v)=U_s 0=0, hence every
real time fixes v. Actual normalized OS vacuum is such a
vector by adopted reconstruction; no new vacuum, sign or
normalization assumed here.

The precise positive H from earlier theorem is consequently
the energy corresponding to the time group under plus-i
generator convention; no joint spectral representation.
The earlier transverse unitary group commutes with U(t);
the explicit product group ℝ×Transverse and physical witness
packaging, if needed for owner Step19(a), should be performed
on actual data and separately identified. Original physical
source, Gram correction/positivity, normalization, translation
and bound assumptions remain explicit upstream inputs.
This is not a proof that those suppliers exist.

## 6. Independent exact symbolic and analytic boundary checks

check_ftc_review.py uses formal u=exp(iθ), t=kθ for signed
integer k, real θ (no floating fit), exact complex exponential
antiderivative incl zero energy, rational orthogonal rotated
3×3 spectral examples. Twenty-seven triples incl zero and
repeated energy and five signed times. Counts: 15 scalar
derivative/primitive identities, 135 weighted oriented FTC,
135 range-oriented FTC, 108 converse graph identities,
270 covariance, 270 fixed-vector checks (933 exact symbolic
identities). Eight deliberate wrong variants rejected:
dropping R weight on left, dropping i, flipping negative
time orientation, replacing signed t by |t|, incorrect
resolvent shift +R instead of −R, x+i v wrong reverse graph,
wrong derivative −iH, dropping R on range-left identity.
These are independent finite arithmetic sign tests, not
a substitute for the infinite-dimensional domain proof.

Analytic boundary guards: S.H=ℓ²(n≥1), H e_n=n e_n.
x_n=1/n lies in ℓ² but cannot have strong derivative because
coordinatewise derivative would be constant i (not in ℓ²).
In contrast y_n=1/n gives x=R y with x_n=1/[n(n+1)]
and derivative i/(n+1) in ℓ². This x is in dom H but cannot
belong to ran R² since inverse preimage would have entries
(n+1)/n≥1, not square summable. Thus proving merely derivative
on ran R² would fall short, and asserting every vector is
differentiable would be false. Candidate proves exactly ran R.
2122 finite exact rational arithmetic checks accompany the
analytic argument (diverging coordinate derivative partial
norm²=N and R² preimage partial norm²≥N). Boundary checks
are illustrative and analytically decisive, not claims of
finite testing proving general domain theorem.

## 7. Fresh strict independent replay

PhaseFTC and RealTimeDomain independently compiled serially under
Lean -j1 --trust=0 -DwarningAsError=true, EXIT0 both, isolated
review outputs and previously independently compiled exact
dependencies. Expanded axiom audit reports exactly all 12
public declarations, all 12 standard-only axiom sets
contained in propext / Classical.choice / Quot.sound, no
sorryAx, no warning/error. Author 7-file lock verified
before and after replay. All logs and regression scripts retained.
No transient generated oleans to archive.

**PASS exactly this lock.** No later combined representation,
Minkowski continuation, cone, Poincaré or other owner module
covered by this review.
