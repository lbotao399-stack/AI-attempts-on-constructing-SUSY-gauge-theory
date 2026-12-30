# Independent native-Dot audit: actual Step19 Euclidean generator

Operator Renko6626. Independently assigned native Dot reviewer,
same model family, not external human/cross-family acceptance.
Owner PR #1639 Step19 progress after adopted #2107/#2091 compact
physical reconstruction. No Codex, remote writes, candidate proof
edits, or scientific score change.

## Verdict

**PASS, actual positive selfadjoint Euclidean time generator on the
same canonical OS Hilbert under the prior explicit physical
reconstruction suppliers.** No independent Hilbert or energy
operator selected. Domain proved exactly all vectors with a
strong right time derivative, H equal to negative derivative;
H closed/selfadjoint/dense and nonnegative quadratic form,
bounded time/transverse action preserving domain and commuting with
H, same normalized vacuum in domain with zero H under the
earlier reconstruction. Does not prove physical reconstruction
inputs or original source existence; no spectral representation,
forward cone, exact Lorentz covariance or supercharge statement.

## Source and toolchain pins

Adopted #2107 on main 01a6a06991cdd06a54de250f7fea00e4fda47581,
exact CanonicalOSFlow.lean Git blob
3d536b67da58e70273c989d2bb30b7ad35de434f,
SHA256 947c9736467905b41c20c81cf138d5ac79434d4f0598ebda513f798e723af341.
Checked directly against Git blob and cached actual source; identical.
PhysicalCompactReconstruction uses same exact typed source
(Canonical.completion on S', hpos, actual reflected kernel and target
normalization). Prior reconstruction independently reviewed.

Owner Lean 4.32.0, Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997.
Two missing prebuilt leaf modules for unbounded LinearPMap are exact
unchanged pinned local source:
- Mathlib/Topology/Algebra/Module/LinearPMap.lean Git blob
  a7d9549f25f4d5d2284a6f0f0b2b1578466851f5,
  SHA256 9c28a8fe4fca61b1cd684c1c2a2337cc83c8d2c459ed8d4c9cf18602055b34bd.
- Mathlib/Analysis/InnerProductSpace/LinearPMap.lean Git blob
  da112f39df47a6f7dfbf181b390ee0340e3b2dec,
  SHA256 91bf05dd6a1a3de72d36b09ea1dfda2dee0f4bb946b85a13c6b67e373e3841c8.
Both cached sources cmp byte-identical from pinned Mathlib commit,
no import-header changes, no broad download/rebuild. Independently
compiled both with -j1 --trust=0 into review overlay, only these
leaf modules rebuilt. Lean searches existing Mathlib prefix from the
first path. A first isolated empty overlay lacked symlinks to cached
preexisting dependencies and reported missing
Mathlib.LinearAlgebra.LinearPMap; diagnostic initial-overlay.log
retained. Constructed independent symlink forest to existing cached
Mathlib build, with only two target ancestor directories real and
target file-stems excluded. Both exact leaves then compiled.
No modification of owner dependency files or author overlay,
no rebuilding whole graph. Exclude all overlay symlink and binary
files from archive.

## 1. Same actual bounded flow and vector averaging

Prior adopted CanonicalOSFlow.TranslationFlow S P has E(t),U(v) on
same actual completion S.H from given reflected Gram, E(s+t)=E(s)E(t),
norm≤1, selfadjoint, positive bounded form, E0=I, strong time
continuity per vector; transverse translation group commutes and is
strongly continuous. This is the input F, not E(t) reconstructed
independently by spectral calculus.

eOrbit(t)=E(t.toNNReal)x extends continuously to negative real t
by E0 x=x; weightedOrbit e^-t times it is Bochner interval-integrable
by continuity. A=∫₀¹ e^-t E(t)x dt is the literal vector integral;
complex linearity via orbit/integral linearity, norm≤1 using
e^-t≤1 on [0,1] and contraction. No operator-valued norm continuity
or operator-valued Bochner integral asserted. A selfadjoint via
inner product through integral on right, conjugation identities on
left and real scalar weight. It commutes with same E(s),U(v) by
semigroup/group commuting equations and bounded CLM passing through
vector integral. B=I−e^-1 E(1) bounded, selfadjoint. Neumann lemma
IsUnit(1−T) since ||e^-1 E(1)||≤e^-1<1. Thus actual bounded
inverse B^-1, injectivity and surjectivity. Does not require
||E(1)||<1 (indeed vacuum fixed).

## 2. Strong derivative and actual unbounded H

For s≥0, E(s)A x = e^s∫_s^{s+1} e^-r E(r)x dr by actual
semigroup law and shift substitution. Derivative at 0 of the
moving interval (globally continuous extended integrand suffices
for FTC) is e^-1 E(1)x−x; product rule adds A x. Hence genuine
right derivative **A x−B x**. The identity with actual orbit
only used on Ici 0; no negative-time action or norm
differentiability. Zero A x forces derivative of zero orbit zero
by uniqueDiffWithinAt Ici 0, Bx=0⇒x=0. Thus A injective, in fact
this uses only contraction/strong continuity and B invertibility.

A bounded selfadjoint and kerA=⊥ implies (range A)⊥=ker A†=⊥
(exact Mathlib orthogonal_range), double-orthogonal closure
gives dense range, not range all Hilbert. Domain is range A
submodule; linear equivalence onto range via injectivity (no
bounded A^-1 assertion). Actual Lean LinearPMap H=(B−A)A^-1 on
range A, well-defined and linear. H(Ax)=Bx−Ax negative derivative
of E(t); (H+I)A=B, sign correct. For x=Aa,y=Ab symmetry
follows using A,B selfadjoint and commuting (inner anti-linear
first convention retained), not assuming symmetry of H.

H+I onto S.H using B onto and domainEquiv. Inspected actual
Mathlib adjoint: domain requires continuity of x↦inner(y,T x)
on T.domain; dense domain gives unique Riesz extension (junk
case only non-dense), and formal adjoint pairing certified.
First prove H dense, hence genuine adjoint association and H≤H†
from formal symmetry. For z∈domH†, choose x∈domH with
(H+I)x=(H†+I)z by surjectivity. Then <z−x,(H+I)v>=0 for all
v∈domH by both actual adjoint pairing and symmetry.
Ontoness lets choose v such that (H+I)v=z−x, norm² zero⇒z=x,
H†z=Hx. Reverse comparison in LinearPMap includes domain
inclusion AND equal evaluations; genuine operator equality,
not merely symmetry or abstract essential-selfadjointness.
Actual Mathlib IsSelfAdjoint definition adjoint=operator,
IsClosed via established adjoint graph closure theorem.

## 3. Full derivative domain, positive form, commute and vacuum

GeneratorDomain conversely takes any v with strong right
derivative z. For x∈domH, selfadjointness E(t) gives
<v,E(t)x>=<E(t)v,x>. Derivatives of both scalar maps in real t
are <v,−Hx> and <z,x>. Uniqueness on Ici 0 yields
<−z,x>=<v,Hx>, so actual Mathlib
mem_adjoint_domain_of_exists implies v∈domH†. Already H†=H
gives v∈domH, exact −Hv=z by uniqueness. Thus domain iff
genuine strong right derivative, not only a core. No circular
preexisting spectral generator.

Nonnegative quadratic form: f(t)=Re<v,E(t)v>≤||v||²=f(0)
via norm contraction/Cauchy–Schwarz. At domain vector derivative
f'(0+)=-Re<v,Hv> using canonical real inner product
InnerProductSpace.rclikeToReal ℂ on same complex H. Right slope
on Ioi 0 nonpositive; actual limit nonpositive; hence
Re<v,Hv>≥0. No incorrect two-sided max argument at boundary
or spectrum theorem claimed. Fixed vector v (all E(t)v=v)
constant eOrbit⇒right derivative zero⇒v∈domH and Hv=0. For
bounded time/transverse operations commute E orbit, compose
strong derivative by their actual CLMs restricted scalars ℝ,
then converse domain theorem: E(t) and U(v) preserve domain
and H E(t)x=E(t)H x, H U(v)x=U(v)H x. Actual domain/evaluation
commutation rather than purely formal symbols. Spatial inverse
gives domain equality if needed.

PhysicalGenerator composes directly with adopted exact
reconstructPhysicalCompact, returning its canonical same S'
reflected Gram, hpos, F, norm1 of actual planted empty-word
vacuum and both bounded action fixedness. Generic fixed-vector
theorem yields actual Ω∈domH with norm1, HΩ=0, E(t)Ω=Ω,
U(v)Ω=Ω on that very Hilbert. All previous physical hypotheses
explicit: d16 compact source and CompactRPSourceData, hA/hid same
actual full-word correction identity, hS translation invariance,
global bounded diagonal orbit hbound, actual finite lattice
denominator hden and cutoff identification hidentify. Not
reconstructed from supplied diagonal data or separate theory.

## 4. Independent analytic/finite tests

check_generator.py uses exact Fraction diagonal matrices for
integer λ≥0 and rational orthogonal conjugations (3/5,4/5
rotations) with vacuum and optional degenerate spatial rotation.
Formal z=e^-1 and rational 0<z<1 substitutions check exact
algebraic A_i=(1-z^(λ+1))/(λ+1), B_i=1-z^(λ+1),
(H+I)A=B onto, symmetry/nonnegative form, derivative A−B,
vacuum, and actual commuting time/space matrices. Substitution
is an algebraic diagnostic, not computing physical exponent
at z≠e^-1. 336 cases for each of four grouped families.

Genuine scope example on ℓ²(N): E(t)e_n=e^-nt e_n,
A_n=(1-e^-(n+1))/(n+1), B_n bounded above and away zero.
Range A exactly vectors ((n+1)v_n)∈ℓ². v_n=1/(n+1)
belongs to ℓ² but not domain, weighted norm² partial sums N.
Confirms dense range need not be all Hilbert and SC does not
mean every vector differentiable. Seven finite partial sums
support exact arithmetic, not the general theorem. Seven
mutations detected: flipped H sign, dropped e^-1 in B causes
vacuum singular, wrong exponent sign singular at λ=1,
wrong endpoint sign, missing A product-rule term, mistaken
all-Hilbert domain, noncommuting spatial matrix. Commuting H/U
alone does not imply Lorentz spectral cone (e.g. H=0 and
nontrivial spatial unitary group can satisfy these bounded
operator conditions yet spectrum not forward cone).

## Final lock and strict independent replay

The actual five final source modules plus Audit match unchanged hashes
captured before compilation and the author final SHA256SUMS. All five
new modules compiled independently with -j1 --trust=0
-DwarningAsError=true into isolated review objects after rebuilding
only the two exact Mathlib leaves described above. Adopted Step18
packet/semigroup/hilbert locks verified, and all five adopted core
source blobs independently extracted from exact main adoption tree and
compared byte-identical (PhysicalCompactReconstruction 6d586a545feead4809c1f1c69eeee727f3fe86fa,
CanonicalOSFlow 3d536b67da58e70273c989d2bb30b7ad35de434f,
CanonicalSourceFlow ed70238a098ba2d746391734ebc3dc48be300c79,
ActualWordFlow bae1ad3a4969578feab862a32478488ebefadb29,
CanonicalCompletion cbf525dc173f341096987b236f8e76a15ef7a57c).
Exact expanded Audit.lean matches **58 distinct named declarations**,
all standard-only propext, Classical.choice, Quot.sound; no sorryAx
or additional axioms. Verified strict independent module and audit
logs; original source and global library files untouched. Source
locks and evidence logs listed in REVIEW_SHA256SUMS; generated
Mathlib overlay symlink forest and binaries excluded.
No formal spectral calculus identification E(t)=e^-tH, real-time
unitary exp(itH), joint P0/spatial momentum identification, forward
cone or Lorentz group constructed here. This is the Euclidean
generator receipt, not completion of Step19(a,b,c) or the final
SYM existence proof.
