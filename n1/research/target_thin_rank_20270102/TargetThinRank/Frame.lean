import TargetThinRank.Kernel

/-! A uniform lower bound for perturbed finite sets of effective columns. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}

variable {ν : ℕ}

def synthesis (U : Fin ν → E) : (Fin ν → ℂ) →ₗ[ℂ] E where
  toFun a := ∑ j, a j • U j
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' z x := by simp [Finset.smul_sum, mul_smul]

def lower (U : Fin ν → E) (b : ℝ) : Prop :=
  ∀ a, b * ‖a‖ ≤ ‖synthesis U a‖

theorem perturb (C U : Fin ν → E) (a : Fin ν → ℂ) :
    ‖synthesis C a - synthesis U a‖ ≤ (∑ j, ‖C j - U j‖) * ‖a‖ := by
  simp only [synthesis, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_sub_distrib,
    ← smul_sub, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm a j) (norm_nonneg _)

theorem retain {C U : Fin ν → E} {b : ℝ} (h : lower C b)
    (e : (∑ j, ‖C j - U j‖) ≤ b/2) : lower U (b/2) := by
  intro a
  have t := (perturb C U a).trans (mul_le_mul_of_nonneg_right e (norm_nonneg a))
  linarith only [h a, t, norm_sub_norm_le (synthesis C a) (synthesis U a)]

theorem independent {U : Fin ν → E} {b : ℝ} (h : lower U b) (hb : 0 < b) :
    Function.Injective (synthesis U) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have t := h a
  rw [ha, norm_zero] at t
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right t hb)

end
end TargetThinRank

#print axioms TargetThinRank.synthesis
#print axioms TargetThinRank.lower
#print axioms TargetThinRank.perturb
#print axioms TargetThinRank.retain
#print axioms TargetThinRank.independent
