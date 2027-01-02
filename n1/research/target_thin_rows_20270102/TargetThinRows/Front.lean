import TargetThinRows.Coordinates

/-! Retain the bounded earlier columns of each measured row. Only its diagonal and later columns are straightened. -/

namespace TargetThinRows
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume TargetThinNull TargetThinRank Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {m n ν h : ℕ} {φ ψ : ℕ → ℕ}
variable {U : Fin ν → E} {B b : ℝ}

def measured (U : Fin ν → E) (P : Fin ν → E →L[ℂ] ℂ) : Fin ν → Fin ν → ℂ :=
  fun j i => P i (U j)

def front (M : Fin ν → Fin ν → ℂ) : Fin ν → Fin ν → ℂ :=
  fun j i => if i ≤ j then if i = j then 1 else 0 else M j i

theorem front_lower {M : Fin ν → Fin ν → ℂ} (hb : 1 ≤ B)
    (h : ∀ i j, j < i → ‖M j i‖ ≤ B) :
    TargetThinRank.lower (front M) ((1+B)^ν)⁻¹ := by
  apply triangular_lower (P := fun i => ContinuousLinearMap.proj i) _ (zero_le_one.trans hb)
  intro i
  refine ⟨(ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun v => by rw [one_mul]; exact norm_le_pi_norm v i)).trans hb,?_,?_,?_⟩
  · simp [front]
  · intro j hij
    simp [front,hij.le,ne_of_lt hij]
  · intro j hji
    simpa [front,not_le.mpr hji] using h i j hji

theorem observed_norm (U : Fin ν → E) {P : Fin ν → E →L[ℂ] ℂ}
    (hb : 0 ≤ B) (hp : ∀ i, ‖P i‖ ≤ B) (a : Fin ν → ℂ) :
    ‖synthesis (measured U P) a‖ ≤ B * ‖synthesis U a‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hb (norm_nonneg _))).mpr
  intro i
  have e : synthesis (measured U P) a i = P i (synthesis U a) := by
    simp only [measured,synthesis, LinearMap.coe_mk, AddHom.coe_mk,Finset.sum_apply,
      Pi.smul_apply,map_sum,map_smul]
  rw [e]
  exact ((P i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hp i) (norm_nonneg _))

end
end TargetThinRows

#print axioms TargetThinRows.measured
#print axioms TargetThinRows.front
#print axioms TargetThinRows.front_lower
#print axioms TargetThinRows.observed_norm
