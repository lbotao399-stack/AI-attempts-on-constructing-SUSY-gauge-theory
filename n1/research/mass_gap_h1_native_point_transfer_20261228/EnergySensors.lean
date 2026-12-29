import D4Bridge.FixedEnergy

/-! Use countably many complex matrix entries for the measured energy. The probes may vary with the sector. Density is needed only outside a null set. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : Ξ → JointSpectrum H) (u : Ξ → ℕ → H) (hd : ∀ᵐ t ∂ν, DenseRange (u t))
    (hm : ∀ n i j : ℕ, Measurable fun t =>
      ⟪u t i,(J t).HP ((n:ℝ)+1)⁻¹ (u t j)⟫_ℂ)

theorem hp_matrix_eq (A : H →L[ℂ] H) (w : ℕ → H) (dense : DenseRange w) :
    (∀ i j, ⟪w i,A (w j)⟫_ℂ = 0) ↔ A = 0 := by
  constructor
  · intro h
    have h₀ (j : ℕ) : A (w j) = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      have hφ : Continuous (fun x : H => ⟪x,A (w j)⟫_ℂ) :=
        continuous_id.inner continuous_const
      have hp : ∀ x : H, ⟪x,A (w j)⟫_ℂ = 0 := fun x =>
        dense.induction_on x (isClosed_eq hφ (continuous_const (y := (0 : ℂ)))) (fun i => h i j)
      exact hp (A (w j))
    exact ContinuousLinearMap.ext (fun x => congrFun
      (dense.equalizer A.continuous (continuous_zero : Continuous fun _ : H => (0 : H))
        (funext h₀)) x)
  · intro h
    simp [h]

def energySet (n : ℕ) : Set Ξ :=
  {t | (J t).HP ((n:ℝ)+1)⁻¹ = 0}

omit [MeasurableSpace Ξ] in
theorem energySet_mono : Monotone (energySet J) := by
  intro m n h t ht
  apply lower_energy_zero _ ht
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact_mod_cast Nat.succ_le_succ h

include hd hm in
theorem energySet_nullMeasurable (n : ℕ) :
    NullMeasurableSet (energySet J n) ν := by
  let B := {t | ∀ i j, ⟪u t i,(J t).HP ((n:ℝ)+1)⁻¹ (u t j)⟫_ℂ = 0}
  have mB : MeasurableSet B := by
    simp only [B, setOf_forall]
    exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
      measurableSet_eq_fun (hm n i j) measurable_const))
  have h : B =ᵐ[ν] energySet J n := by
    filter_upwards [hd] with t ht
    exact propext (hp_matrix_eq _ (u t) ht)
  exact mB.nullMeasurableSet.congr h

#print axioms XuGap.NativeSchwartz.hp_matrix_eq
#print axioms XuGap.NativeSchwartz.energySet
#print axioms XuGap.NativeSchwartz.energySet_mono
#print axioms XuGap.NativeSchwartz.energySet_nullMeasurable
end XuGap.NativeSchwartz
