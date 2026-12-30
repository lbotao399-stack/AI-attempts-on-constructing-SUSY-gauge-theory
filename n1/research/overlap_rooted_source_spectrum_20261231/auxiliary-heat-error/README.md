# Actual paired Wilson heat ket: finite error and full-Hilbert-norm obstruction

Native local Lean4.32 contribution under Yunbo Sun (Renko6626), Issue
#1655 / owner PR #1639. This is a finite, actual linked-kernel supplier
and **method-level obstruction to replacing the actual marked local RG
comparison by whole raw exterior-ket Hilbert norm convergence**. It is
NOT a counterexample to the accepted local analytic heat/mass fit,
not a G obstacle proposal, not a score or complete Step18 claim.
No remote writes or Codex.

## Exact input and scope

Main e6fcc9447fba0cee857f2867d992d46d0c959f77; owner
b7035a5e2169aeff0c66d78e148f1031c4b34e64. Inputs verified by
provenance.py:
- #2101 ActualHeatPairCoefficient432, blob
  4ad5971b26f9ca27c7b8df228ced6332930a0dec, copied BYTE-EXACT as
  existing public donor, not new result. ActualSameSubtraction432,
  blob 33f2fd7c46e819d40a55aac3b9c41c2fc5a8958a, related independent
  restoration and distinct A-family fits, only contextual.
- Heat §§1–3, overlap_gram_heat_dec25.md, 811a954fedcb13e86aaf8f6061994c41a71e7e8d:
  Γ(e^{uH})P = exp(u Tr(HΠ)) exp(D_u) ΨΠ, with complete paired
  occupation components and original constant quaternionic pairing.
  λ contributes twice, and after extracting the positive-band scalar
  the selected positive pattern has coefficient exactly 1. Every
  altered pair contributes exp(-2u|λ|).
- Trajectory §1, overlap_occupied_trajectory_dec24.md,
  861e6c03a5bd8857304e336f339076d1115f7b58:
  fixed selected physical d=3^i, a_s=1/(n_0 L^s), n_s(i)=d/a_s.
  Common §1, overlap_schedule_common_dec26.md,
  c07cdcd69795530093b3566ba10ce8640ca61923, keeps exact common
  bare spacings. Measured contact §1,
  overlap_bilinear_measured_contact_dec27.md,
  de558f8f22bb2a9fc66af3b17f275a7d124ea5a7:
  y=x_N=x+[11/(3π²)]log(a_0/a). Heat §3 uses
  u=ceil((log y)^2).
- Prior source-locked occupied-reference, occupied-native and
  auxiliary-midpoint Lean packets (source identities reverified).
  Actual KernelReindex identifies original linked U01 H with
  owner Paper.hermitianWilson on literal fermionLinks U.
  NativeCAR432 is previously audited source-derived finite bit CAR
  operator port, not a copied arbitrary fermion representation.
  Existing owner Formal/overlay Paper Functional, Step02, Haar,
  Symmetry cached byte-identical; Pfaffian prior cached import header
  only was narrowed (declarations identical). Lean4.32.0, prior
  cached Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997. No
  full native Lean4.19 2324-module gauge graph built.

## Results: linked H and physical paired spectrum

ActualLinkedHeatSpectrum, ActualCompletePairFrame, ActualPairCeiling:
actual Hlinked = wilsonH(linkedConfig N U), unchanged physical linked
kernel, not arbitrary eigenvalues. From exact owner Step02 reindex and
Symmetry, Hermitian and quaternionic structure, H²≥1/2; every
normalized real eigenvector |λ|≥1/2 (conservative). Every actual
eigenspace invariant under the fixed antiunitary with square −1.
Existing GoodPairs theorem now used in each actual eigenspace, not
only on the aggregate positive projection. Orthogonality across
distinct eigenvalues and within each eigenspace and exact span all
proved, producing complete paired orthonormal basis with each λ
twice. Spectrum inherited by reindex, Step02 ‖H‖≤13 gives
|λ|≤13 on every actual regular linked gauge fiber. Pair count exactly
p=6 n^4 from original 12 spin-color slots per coarse site.

ActualPairScalar: actual frame W, Hermitian spectral representation,
actual Safe, original native polarity equals owner's series, exact
occupied projection in this same frame; positive energy
plusEnergy(λ)=Tr(Hlinked Π) as complex equality (real RHS).
No scalar divided by bra/coefficient, no trace-Gibbs reinterpretation.

ActualPairForm: the canonical ordered pair frame with first partner
minus and second partner plus restores physical quaternionic form
W J_pair Wᵀ=J, not W J_pair Wᴴ. Direct same-frame sign and complex
conjugacy verified for actual H. This identifies the pairing in
Heat §1 rather than supplying a separate fictitious pairing.

## Results: native oriented pure ket, not mixture

NativePairDiagonalHeat: actual native CAR number operator on the
paired eigenframe is diagonal on the full Boolean Fock states.
Each actual native ordered product of selected pair-creation matrices
applied to empty state equals one single-state column with exact
string-sign phase of norm one, using original CAR matrices and
pair slots. Complete paired occupation patterns are distinct;
literal matrix exponential of the actual diagonal number generator
on the sum of ALL oriented native pair columns has the actual
coefficients exp(u∑2λ) and exact scalar extraction. A pair with
λ>0 is occupied in the reference, and removed in a mismatch, not
treated as negative energy or independent half-pair.

NativePairIsometry: the full paired coordinate ket maps isometrically
to its literal native Fock-column Hilbert norm, with its actual
orientation phase. Occupied reference unit norm. No reliance on
arbitrary coordinate norm, cancellation across pair patterns, or
thermal probability mixture.

PairedHeatKetError, PairProductError, ActualPairedKetError, and
PairNormObstruction: fixed positive gap γ, p actual pair count,
complete coefficient product and exact ℓ¹ difference
Σ_o |c_o−δ_{o,o+}| = ∏_j (1+exp(-2u|λ_j|))−1.
Hence native Hilbert norm ≤ (1+exp(-2uγ))^p−1 ≤
exp(p exp(-2uγ))−1. Also crude (2^p−1) exp(-2uγ).
For actual γ=1/2 this is exp(6 n^4 exp(-u))−1.
Linear read on the SAME whole ket gets its finite operator norm times
that budget.

Every changed single-pair pattern is orthogonal (actual native
isometry), and its amplitude has magnitude exp(-2u|λ_j|).
Thus from actual |λ_j|≤13,
**6 n^4 exp(-52u) ≤ ‖scalar-extracted native heat ket − occupied
unit ket‖².** No pointwise sign/cancellation in this Hilbert norm.

ActualHeatScheduleObstruction and NativeHeatTrajectory prove exact
fixed-period relation
6(d/a)^4 = 6(d/a0)^4 exp(4(y−x)/κ), κ=11/(3π²)>0.
With Heat clock u=ceil((log y)^2), y→∞ as a→0, this lower bound
diverges: exponential volume cost outgrows the log-square clock.
This is proved for any sequence satisfying the exact source relations,
including the retained common fixed-period subsequence, with actual
regular linked H gauge fibers and normalized unit occupied patterns
on each. The exact native trace extraction and divergence theorem
both compiled, not an extrapolation from sampled finite arrays.
The sufficient condition for the **upper** budget to vanish is
p exp(-u)→0, which is not met by the actual whole fixed-period raw
ket sequence. This is why using a small finite matrix to infer
uniform raw Hilbert-norm convergence would be invalid.

GuardedNativeRead: same native ordered CAR word applied AFTER its
supplied mass/endcap B (word*B), native matrix element read from
the SAME full Fock ket. Difference controlled by actual linear
operator norm times finite product error. Complex ratio bound
|a/b−c/d|≤ε/τ+C η/τ² when |b|,|d|≥τ>0,
|a−c|≤ε, |b−d|≤η, |c|≤C. Can be used on global integrated
numerators/denominators with proven guard; no configwise division
at zero physical bra and no inferred matching mass fit.

## Boundaries of the claim

The physical Heat §1 exact pairing expansion is the one analyzed
here. The new Lean path supplies actual H, pairing, projection,
scalar trace, and the finite native paired state and its
Hilbert-space isometry. It does NOT yet mechanize the complete
original spin-chiral filled-reference initial/bra/physical mass
and marked-word adapter in the fine regulator, nor prove the
two distinct compensated integrated fits converge. The native
all-pair column sum is the explicitly oriented paired heat input;
the original Heat §1 natural-language identity gives its
interpretation as the physical paired source. The exact quadratic
pairing form and oriented matrix expansion are here formalized,
not the full original chiral-filling/bra equivalence. Do not claim
a new proof of the physical heat functional as a whole.

The divergence concerns this particular raw, scalar-extracted,
whole exterior Hilbert ket, not its normalized line projection or
local marked coefficients. The accepted local heat/mass comparison
uses connected root/hit matrix norms on regular regions, separate
repaired exceptional regions, both families' own A scalar, and
retained actual source functions/contacts. No implication of
nonvanishing normalized local difference, no new obstruction G
label, no refutation of actual Step18. The exact open local
supplier is the uniform row/column/root norm of D_u with all
actual regular and repaired inputs and linked source fit.

## Reproduction and exact diagnostics

15 Lean modules (14 new, one byte-exact prior #2101 donor).
All individual modules strict compiled; fresh `replay.sh` replays
each exact source in dependency order, trust=0, warnings as errors,
-j1 against the already verified owner and prior packet olean.
73 named audit occurrences; 72 distinct declarations, since
actual_eigenpair_basis is intentionally printed twice. Standard
axioms only (or no axioms); no assumptions introduced by sorry.
Dependency and source hashes reverified before replay.

check_heat.py independently exhausts 372 small signed spectral
rosters, 6,216 complete paired native state/coefficient checks,
exact rational weights u=log2/2; exact complex-rational frame
orientation with nonreal partner. Kills all eight mutations:
wrong occupied band, drop factor 2, count one excitation only,
omit CAR phase with reordered finite labels, wrong transpose,
lose partner minus, unguarded denominator, infer whole raw
ket convergence at the log-square clock. Last is a symbolic
growth diagnostic; all-N and actual scale comparison are Lean.
