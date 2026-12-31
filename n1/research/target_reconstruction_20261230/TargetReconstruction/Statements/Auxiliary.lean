import TargetReconstruction.Statements.TargetCutoffs

/-!
# Reflection positivity on the lattice of `Paper.Target`: statements (Steps 5 and 18 (a))

The clause `positive` of `PeriodicLaws` says that the correlations at a fixed period, after the cutoff limit, are reflection positive. The integral of `Paper.Target` is not known to have this at a finite cutoff, because the overlap operator couples
all times. Step 5 compares it with a second integral that has it exactly. This file defines the second integral in closed form and separates the exact part from the part that has to be estimated.

**The auxiliary integral** (`auxIntegral β c u m`). Let `H` be the hermitian Wilson operator. In the overlap operator `(1 + γ₅ sign H)/2` the sign is replaced by `tanh (uH/2)`, a real mass `m` is added, and the weight gets the factor
`det (cosh (uH/2))^(1/2)`. This is the integral of Step 5, in which the filled state is replaced by the evolution `e^{uH}` with a finite `u`: since the trace of `H` is zero,
`det (P₋ + P₊ e^{uH}) = det (1 + γ₅ tanh (uH/2)) · det (cosh (uH/2))` with `P± = (1 ± γ₅)/2`, and one Majorana field gives the square root. (Checked by hand and numerically; the identity is not needed for the statements.)
The gauge coupling `β' t n` of the second integral is another one, since `u` changes it; it may depend on the comparison `t`, like `u` and `m`.

**The exact part** (`AuxiliaryPositive`). The number of sites in each direction is even. The reflection is `t ↦ -t` on the lattice of the links, so `x₃ ↦ -1 - x₃` on the sites of the gluino. No gluino site lies on its two planes, and no plaquette crosses them; so the
cutoff function `c` need not be of positive type. The adjoint of the gluino has the spin matrix `-(C γ₃)`, as in `Paper.conjugation`. **This is a statement about finitely many integrals. It is proved in `Auxiliary/Positive.lean`** (`auxiliaryPositive`), without Fock space. Upstream has the parts of another route:
`integral_reflected_split` (the links) and `midpoint_complex_psd` (the gluino) are proved in Lean, in `overlap_actual_source_20261231/{auxiliary-boundary,auxiliary-midpoint}`; the assembly `actualAuxMarkedFiniteGram`, with the evolution in the
exterior algebra in place of the closed form, is a draft in `native_referee_source_packet187_20261231`.

**The mass.** `m` is an additive mass: `m + (1 + γ₅ tanh (uH/2))/2`. It is not the centered mass of the fit in upstream's notes. By `actual-centered-heat-affine-additive-Pf-contact-reflection.md` a centered mass `m_c` belongs to the additive mass
`m_c/(1 - m_c)`, and the heat time is `u = 2s`; what remains is a constant without fields, which cancels in the quotient, and a contact map on the fields. `AuxiliaryPositive` holds for every real additive mass. In `Compared` the mass, `u` and the fields `Y` are free,
so the contact map (the scaling of the gluino and the constant in the local bilinear) belongs into `Y`.

**The part that has to be estimated** (`Compared`). The correlations of the target, at a fixed period, for each finite family of words in the half `-d/2 < x₃ < 0`, differ from those of the auxiliary integral by at most `r t` for all large cutoffs, where `r t → 0`. The first word stands
reflected on the left. The fields in the auxiliary integral (`Y t n`) may be other lattice fields: with another renormalization, or read on a coarser lattice that belongs to `t`. **The order of the two limits is the one of upstream's argument**: at a fixed `t` the cutoff
is removed first, then `t → ∞`. The estimate contains Steps 7 to 14 for both integrals, with a fitted mass, and also three effects of the reflection: the finite plane is `x₃ = -a/2` and not `x₃ = 0`; the reflected forward plaquette is a backward one; and
`Z` need not commute with the adjoint of the labels. A paper argument is in upstream's packets 175, 181 and 213; it is conditional, and nothing of the estimate is proved in Lean.

**For which periods and cutoffs the estimate can be expected.** Not for all, and the statements ask it only for the given sequence.
1. *The period.* The paper proves the comparison (Step 5) only for a period and a coupling at which the limit `Δ` of the normalized partition function (Step 14) is positive. So `Compared` is to be expected at the periods that Step 15 selects, whose deficits
`-(1/v) log Δ` are bounded, and not at every `d`.
2. *The number of sites.* `AuxiliaryPositive` needs an even number of gluino sites in each direction, and `PositiveFromTwo` asks this for all large cutoffs. The sequence of the notes has it: the periods are `3^i`, the first spacing is `1/(32·3^b)`, and
all later ratios of spacings are powers of three, so the number of sites is `32` times a power of three (`overlap_vacuum_energy_zero_dec26.md`, §6 (b); `overlap_schedule_limits_dec26.md`, §3; for the lattice of the target upstream's packet 213, §1). The other clauses hold for
the same sequence: `periods` since `3^i → ∞` (also along a subsequence), and `cells` with `ℓ = 1/2` and `H = 3^i` (`overlap_schedule_operators_dec26.md`, §3). The clause `blocks` (no mixing of the parities by `Z`) does not concern the number of sites.

**What the hypothesis is worth.** If one only asks that some `Y` exist, `Compared` may be no weaker than the conclusion. Its content is the comparison for the given fields.

**No circle.** No cone, no rotation, no Hilbert space, no vacuum energy.

Numerical test of `AuxiliaryPositive` before the text was fixed: lattices with `1·1·1·4`, `2·1·1·4` and `1·1·1·6` gluino sites, random links, one common boundary, on the smallest lattice also `u` from 0.01 to 20 and `m` from -3 to 5; words without fields, with one gluino and with two. All matrices are positive.
For the overlap operator itself the matrix of the words without fields has a negative eigenvalue on the first two of these lattices, also for links near one.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap ComplexConjugate ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-! ## The auxiliary integral -/

/-- The place of the seam, as in `Paper.latticeIntegral`. -/
def seam (N : ℕ+) : Lattice N := fun _ => ((N.val/2 : ℕ) : ZMod N.val)

/-- `m + (1 + γ₅ tanh (uH/2))/2`. For `m = 0` and `u → ∞` it is the overlap operator. -/
def auxOperator {N : ℕ+} (u m : ℝ) (U : GaugeField N) : FieldOp N :=
  (m:ℂ) • 1 + (1/2:ℝ) • (1 + onSpin gammaFive * cfc (fun h : ℝ => Real.tanh (u*h/2)) (hermitianWilson (seam N) U))

/-- `det (cosh (uH/2))^(1/2)`. -/
def auxWeight {N : ℕ+} (u : ℝ) (U : GaugeField N) : ℝ :=
  Real.exp ((trace (cfc (fun h : ℝ => Real.log (Real.cosh (u*h/2))) (hermitianWilson (seam N) U))).re / 2)

/-- **The auxiliary integral.** -/
def auxIntegral {N : ℕ+} (β : ℝ) (c : SU2 → ℝ) (u m : ℝ) (F : GaugeField (N*2) → Grassmann N) : ℂ :=
  ∫ U, ((wilsonWeight β c U * auxWeight u (fermionLinks U) : ℝ) : ℂ) * berezin (gaussian (onSpin chargeConj * auxOperator u m (fermionLinks U)) * F U) ∂gaugeMeasure (N*2)

/-- Its normalized expectation value. -/
def auxExpectation {N : ℕ+} (β : ℝ) (c : SU2 → ℝ) (u m : ℝ) (F : GaugeField (N*2) → Grassmann N) : ℂ :=
  auxIntegral β c u m F / auxIntegral (N:=N) β c u m fun _ => 1

/-! ## The reflection -/

/-- The reflection of the time on a lattice. -/
def mirrorSite {N : ℕ+} (y : Lattice N) : Lattice N := Function.update y 3 (-y 3)

/-- The reflected links. A link in the direction of the time comes from the reversed link. -/
def mirrorLinks {N : ℕ+} (U : GaugeField N) : GaugeField N := fun e =>
  if e.2 = 3 then (U (mirrorSite (e.1 + unitStep 3), 3))⁻¹ else U (mirrorSite e.1, e.2)

/-- The site of the gluino at the reflected point: `fineSite (mirrorGluinoSite x) = mirrorSite (fineSite x)`. -/
def mirrorGluinoSite {N : ℕ+} (x : Lattice N) : Lattice N := Function.update x 3 (-1 - x 3)

/-- `θ` is the adjoint on the Grassmann algebra: antilinear, it reverses products, and it maps the gluino to the reflected site with the spin matrix `-(C γ₃)`. There is exactly one such map (`exists_mirror`, `IsMirror.unique`). -/
structure IsMirror {N : ℕ+} (θ : Grassmann N → Grassmann N) : Prop where
  add : ∀ x y, θ (x + y) = θ x + θ y
  smul : ∀ (z : ℂ) x, θ (z • x) = conj z • θ x
  one : θ 1 = 1
  mul : ∀ x y, θ (x * y) = θ y * θ x
  gluino : ∀ x α a, θ (gluino (x,α,a)) = ∑ β, (-(chargeConj * gamma 3) β α) • gluino (mirrorGluinoSite x,β,a)

/-- The links in the closed half `t ≤ 0`, between the two planes of the reflection. -/
def PastLink {N : ℕ+} (e : Paper.Lattice (N*2) × Fin 4) : Prop :=
  if e.2 = 3 then (e.1 3).valMinAbs < 0 ∨ e.1 3 = (N.val : ZMod (N*2 : ℕ+).val) else (e.1 3).valMinAbs ≤ 0 ∨ e.1 3 = (N.val : ZMod (N*2 : ℕ+).val)

/-- **An observable of the past**: it depends on the links in the closed half, and it is a polynomial in the gluino at the sites with a negative time. (The row of sites at the seam has the time `d/2`, so it is not among them.) -/
structure InPast {N : ℕ+} (X : GaugeField (N*2) → Grassmann N) : Prop where
  tame : ∀ r : Grassmann N →ₗ[ℂ] ℂ, Measurable (fun U => r (X U)) ∧ ∃ C, ∀ U, ‖r (X U)‖ ≤ C
  links : ∀ U U', (∀ e, PastLink e → U e = U' e) → X U = X U'
  gluino : ∀ U, X U ∈ Algebra.adjoin ℂ {g : Grassmann N | ∃ x α a, (x 3).valMinAbs < 0 ∧ g = gluino (x,α,a)}

/-! ## The statements -/

/-- **The exact part of Step 5**: the auxiliary integral is reflection positive, for each even number of sites, each cutoff function, each coupling, each `u ≥ 0` and each real mass, for observables of both parities. Proved in `Auxiliary/Positive.lean`. -/
def AuxiliaryPositive : Prop :=
  ∀ (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (u m : ℝ), Even N.val → IsCutoff c → 0 ≤ u → ∀ θ : Grassmann N → Grassmann N, IsMirror θ →
    ∀ (k : ℕ) (X : Fin k → GaugeField (N*2) → Grassmann N), (∀ i, InPast (X i)) →
      ∃ r : ℝ, 0 ≤ r ∧ auxExpectation β c u m (fun U => ∑ i, ∑ j, θ (X i (mirrorLinks U)) * X j U) = r

/-- All supports are in the half `-d/2 < x₃ < 0`. -/
def InHalf (d : ℝ) (w : Word V) : Prop := ∀ e ∈ w, ∀ x ∈ tsupport e.2, -(d / 2) < x 3 ∧ x 3 < 0

/-- The product of the fields of a word, for a lattice field `Y v f` with label `v` and test function `f`. -/
def product {N : ℕ+} (Y : V → Test → GaugeField (N*2) → Grassmann N) (w : Word V) (U : GaugeField (N*2)) : Grassmann N := (w.map fun e => Y e.1 e.2 U).prod

/-- The fields in the auxiliary integral: of the past for all large cutoffs, if the test function is in the past. -/
def PastFields (d : ℝ) (N : ℕ → ℕ+) (Y : ℕ → ∀ n, V → Test → GaugeField (N n*2) → Grassmann (N n)) : Prop :=
  ∀ t v (f : Test), HasCompactSupport f → (∀ x ∈ tsupport f, -(d / 2) < x 3 ∧ x 3 < 0) → ∀ᶠ n in atTop, InPast (Y t n v f)

/-- **The estimate of Step 5**, at the fixed period `d`: for each finite family of words in the half, with the reflected words `w'`, the correlations of the target and those of the auxiliary integral differ by at most `r t` for all large cutoffs, and `r t → 0`. -/
def Compared (o : Ops V) (d : ℝ) (c : SU2 → ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ+) (F : ∀ n, SiteFields o (N n)) (β' u m : ℕ → ℕ → ℝ) (Y : ℕ → ∀ n, V → Test → GaugeField (N n*2) → Grassmann (N n)) : Prop :=
  ∀ (k : ℕ) (w w' : Fin k → Word V), (∀ i, Separate d (w i) ∧ InHalf d (w i)) → (∀ i, Reflected o (w i) (w' i)) →
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ t, ∀ᶠ n in atTop, ∀ θ : Grassmann (N n) → Grassmann (N n), IsMirror θ → ∀ i j,
      ‖(F n).value d (β n) c (w' i ++ w j) - auxExpectation (β' t n) c (u t n) (m t n) (fun U => θ (product (Y t n) (w i) (mirrorLinks U)) * product (Y t n) (w j) U)‖ ≤ r t

/-- The clause `positive` of `PeriodicLaws`, for one period. -/
def Positive (o : Ops V) (d : ℝ) (S : Word V → ℂ) : Prop :=
  ∀ n (c : Fin n → ℂ) (w w' : Fin n → Word V), (∀ k, Separate d (w k) ∧ InHalf d (w k)) → (∀ k, Reflected o (w k) (w' k)) →
    ∃ r : ℝ, 0 ≤ r ∧ ∑ k, ∑ l, conj (c k) * c l * S (w' k ++ w l) = r

/-- **Positivity of the limit from approximate positivity.** For each family the forms at the cutoffs `n` come arbitrarily near to the real numbers `r ≥ 0`. -/
def PositiveFromApproximate : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (d : ℝ) (G : ℕ → Word V → ℂ) (S : Word V → ℂ), 0 < d →
    (∀ w, Separate d w → Tendsto (fun n => G n w) atTop (𝓝 (S w))) →
    (∀ k (c : Fin k → ℂ) (w w' : Fin k → Word V), (∀ i, Separate d (w i) ∧ InHalf d (w i)) → (∀ i, Reflected o (w i) (w' i)) →
      ∀ ε > 0, ∃ᶠ n in atTop, ∃ r : ℝ, 0 ≤ r ∧ ‖∑ i, ∑ j, conj (c i) * c j * G n (w' i ++ w j) - r‖ ≤ ε) → Positive o d S

/-- **Step 5 and the limit give the clause `positive`.** -/
def PositiveFromTwo : Prop :=
  AuxiliaryPositive → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (d : ℝ) (c : SU2 → ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ+) (F : ∀ n, SiteFields o (N n)) (S : Word V → ℂ)
    (β' u m : ℕ → ℕ → ℝ) (Y : ℕ → ∀ n, V → Test → GaugeField (N n*2) → Grassmann (N n)), 0 < d → IsCutoff c →
    (∀ᶠ n in atTop, Even (N n).val) → (∀ t, ∀ᶠ n in atTop, 0 ≤ u t n) →
    (∀ w, Separate d w → Tendsto (fun n => (F n).value d (β n) c w) atTop (𝓝 (S w))) → PastFields d N Y → Compared o d c β N F β' u m Y → Positive o d S

end
end TargetReconstruction
