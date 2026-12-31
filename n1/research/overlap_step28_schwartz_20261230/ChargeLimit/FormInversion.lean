import ChargeLimit.FormMatrix

/-! Pauli inversion on arbitrary sesquilinear entries.
The matrix of four complex coefficients is square. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}

variable {C : Carrier G} {u v w z : C.H}

namespace Gaps

def toMixed : (Fin 4 → ℂ) →ₗ[ℂ] Fin 2 → Fin 2 → ℂ where
  toFun v i j := ∑ μ, mixedWeight i j μ * v μ
  map_add' x y := by ext i j; simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    ext i j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def toLower (m : Fin 2 → Fin 2 → ℂ) (μ : Fin 4) :=
  ∑ j, ∑ i, (sigma μ j i / 4) * m i j

lemma reconstruct (v : Fin 4 → ℂ) : toLower (toMixed v) = v := by
  ext μ
  change (∑ j, ∑ i, (sigma μ j i / 4) * ∑ ν, mixedWeight i j ν * v ν) = v μ
  simp only [Finset.mul_sum,← mul_assoc]
  conv_lhs =>
    enter [2,j]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,inverse_weight]
  simp

theorem recover_mixed (m : Fin 2 → Fin 2 → ℂ) : toMixed (toLower m) = m := by
  have hd : Module.finrank ℂ (Fin 4 → ℂ) = Module.finrank ℂ (Fin 2 → Fin 2 → ℂ) := by
    rw [Module.finrank_pi,Module.finrank_pi_fintype]
    simp
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := toMixed)).mp (Function.LeftInverse.injective (show Function.LeftInverse
      toLower toMixed from reconstruct))
  obtain ⟨v,rfl⟩ := hs m
  rw [reconstruct]

theorem mixed_recovery (f g : Bool → Fin 2 → C.H) (i j : Fin 2) :
    mixedForm f g i j = 2 * ∑ μ, sigma μ i j * lowerForm f g μ := by
  have he := congrFun (congrFun (recover_mixed (mixedForm f g)).symm i) j
  rw [he]
  change (∑ μ, mixedWeight i j μ * lowerForm f g μ) = _
  simp only [mixedWeight,mul_assoc,Finset.mul_sum]

end Gaps
end ChargeLimit.Heat
