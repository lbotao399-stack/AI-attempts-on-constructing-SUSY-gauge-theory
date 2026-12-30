import OsFiniteClaim
import OsSpinTopology

/-!
# Bochner integration against Haar measure on the group of spatial rotations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable [MeasurableSpace rotations] [BorelSpace rotations] (μ : Measure rotations)
variable [μ.IsHaarMeasure]

theorem rotation_integrable {E : Type} [NormedAddCommGroup E] {f : rotations → E}
    (h : Continuous f) : Integrable f μ := by
  letI := spin_compact
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuous_average : Continuous (fun f : C(rotations,ℂ) => ∫ k, f k ∂μ) := by
  letI := spin_compact
  let a : C(rotations,ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ k, f k ∂μ
      map_add' := fun f g => integral_add (rotation_integrable μ f.continuous)
        (rotation_integrable μ g.continuous)
      map_smul' := fun z f => integral_smul z f }
  have e (f : C(rotations,ℂ)) : ‖a f‖ ≤ μ.real univ * ‖f‖ := by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => f.norm_coe_le_norm x)
  exact (a.mkContinuous (μ.real univ) e).continuous

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {W : rotations →* (H ≃ₗᵢ[ℂ] H)}

theorem average_pair (c : ∀ v, Continuous (fun k => W k v)) (f : C(rotations,ℂ)) (v z : H) :
    ⟪z,spinAverage μ W f v⟫_ℂ = ∫ k, f k * ⟪z,W k v⟫_ℂ ∂μ := by
  have a := (innerSL ℂ z).integral_comp_comm
    (rotation_integrable μ (f.continuous.smul (c v)))
  refine a.symm.trans (integral_congr_ae (Eventually.of_forall ?_))
  intro k
  change ⟪z,f k • W k v⟫_ℂ = _
  rw [inner_smul_right]

theorem average_move (c : ∀ v, Continuous (fun k => W k v)) (f : C(rotations,ℂ))
    (v : H) (x : rotations) :
    W x (spinAverage μ W f v) = ∫ k, f (x⁻¹ * k) • W k v ∂μ := by
  letI := spin_topological
  have j := (W x).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
    (rotation_integrable μ (f.continuous.smul (c v)))
  refine j.symm.trans ?_
  rw [← integral_mul_left_eq_self (fun k => f (x⁻¹ * k) • W k v) x]
  apply integral_congr_ae
  refine Eventually.of_forall ?_
  intro y
  change W x (f y • W y v) = f (x⁻¹ * (x*y)) • W (x*y) v
  rw [map_smul,inv_mul_cancel_left,map_mul]
  rfl

#print axioms OsReflection.rotation_integrable
#print axioms OsReflection.continuous_average
#print axioms OsReflection.average_pair
#print axioms OsReflection.average_move
end OsReflection
