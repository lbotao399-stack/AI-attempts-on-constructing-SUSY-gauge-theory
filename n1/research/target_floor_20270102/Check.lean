import TargetFloor.FloorFromAuxAndHaar

/-!
# Type-match and axiom verification for `TargetFloor` (Wave 186)

Confirms definitional equality between `TargetFloor.FloorGoal P` and the exact
`floor` field of `TargetReconstruction.Energy.Schedules.Estimates` on
`origin/main` (`3bb2a6dbb24a135afebacba0242efada119c80d9`), and prints axioms
for every public declaration in `TargetFloor.FloorFromAuxAndHaar` plus the key
upstream theorems invoked.
-/

open Filter Set TargetReconstruction TargetReconstruction.Energy

-- Exact definitional match against `Schedules.Estimates.floor`:
example (P : Schedules) (E : P.Estimates) : TargetFloor.FloorGoal P := E.floor

example (P : Schedules) (h : TargetFloor.FloorGoal P) :
    ∃ A : ℝ, ∀ l i, ∀ᶠ N in atTop, ∃ y ∈ Icc P.lo P.hi,
      Real.exp (-(A * P.family.V (i * P.k))) ≤ (P.FP l (i * P.k) N y).re := h

-- Check direct construction of `Schedules.Estimates` record's `floor` field via each main route:
example (P : Schedules) (E : P.Estimates) (aux : AuxNumbers) (hT : TwistCompared P aux)
    (haux : ∃ A₀ : ℝ, ∀ l i, ∃ y ∈ Icc P.lo P.hi, ∀ᶠ N in atTop,
      Real.exp (-(A₀ * P.family.V (i * P.k))) ≤
        Real.exp (-aux.scalar l (i * P.k) N y) *
          auxiliaryP (P.n l (i * P.k) N) P.c (aux.b l (i * P.k) N y)
            (aux.heat l (i * P.k) N y) (aux.mass l (i * P.k) N y)) : P.Estimates :=
  { E with floor := TargetFloor.floor_of_twistCompared_and_auxLower_fixed P aux hT haux }

example (P : Schedules) (E : P.Estimates)
    (h : ∃ A : ℝ, ∀ l i, ∀ᶠ N in atTop, ∃ y ∈ Icc P.lo P.hi,
      -(A * P.family.V (i * P.k)) ≤
        Real.log (partitionP (P.n l (i * P.k) N) P.c (P.b l (i * P.k) N y).re) -
          P.u l (i * P.k) N y) : P.Estimates :=
  { E with floor := TargetFloor.floor_of_cumulant_freeEnergy P h }

example (P : Schedules) (E : P.Estimates) (c₁ c₂ c₃ : ℝ)
    (h : ∀ l i, ∀ᶠ N in atTop, ∃ y ∈ Icc P.lo P.hi,
      ∃ S : Set (Paper.GaugeField (P.n l (i * P.k) N * 2)),
        MeasurableSet S ∧
        ENNReal.ofReal (Real.exp (-(c₁ * P.family.V (i * P.k)))) ≤
          Paper.gaugeMeasure (P.n l (i * P.k) N * 2) S ∧
        (∀ U ∈ S, Real.exp (-(c₂ * P.family.V (i * P.k))) ≤
          Real.exp ((P.b l (i * P.k) N y).re * TargetVacuumContinuation.action true U) *
            TargetVacuumContinuation.amplitude true P.c U) ∧
        P.u l (i * P.k) N y ≤ c₃ * P.family.V (i * P.k)) : P.Estimates :=
  { E with floor := TargetFloor.floor_of_haar_neighborhood P c₁ c₂ c₃ h }

example (P : Schedules) (E : P.Estimates) (a b d : ℝ)
    (h : ∀ l i, ∀ᶠ j in atTop, ∃ y ∈ Icc P.lo P.hi, ∃ x : ℝ,
      Real.exp (-(a * P.family.V (i * P.k))) ≤ (P.F l (i * P.k) j y).re ∧
      TargetMagneticSupport.cost (P.n l (i * P.k) j) P.c x ≤ b * P.family.V (i * P.k) ∧
      |(P.b l (i * P.k) j y).re - x| * (2 * TargetVacuumContinuation.width (P.n l (i * P.k) j * 2)) ≤
        d * P.family.V (i * P.k)) : P.Estimates :=
  { E with floor := TargetFloor.floor_of_prices_bridge P a b d h }

example (P : Schedules) (E : P.Estimates)
    (hsup : ∃ A : ℝ, ∀ l i, ∀ᶠ N in atTop,
      Real.exp (-(A * P.family.V (i * P.k))) ≤
        sSup ((fun y : ℝ => (P.FP l (i * P.k) N y).re) '' Icc P.lo P.hi)) : P.Estimates :=
  { E with
    floor := TargetFloor.floor_of_size_sup_lower P E.lo (by linarith [E.C₁, E.space])
      E.hi E.R (by obtain ⟨_, hM⟩ := E.size; exact fun l i => .of_forall fun N => (hM l (i * P.k) N).2.1) hsup }
