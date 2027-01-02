import ExactContacts.Reflection
import ExactContacts.Inverse

/-! # The coefficient and scalar parts commute with reflection -/

noncomputable section
open LatticeGap LatticeDag.Symmetry SectorGap.LocalOrder
open SectorGap.LocalOrder.Wick (scaleBy clean constant)
namespace ExactContacts

theorem mirror_unit (a s : ℝ) (μ : Fin 4) (p : Factor) :
    scaleBy a s (reflFactor μ p) = Wick.unit a s p.1.weight • reflFactor μ p := by
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),i⟩
  · rw [reflFactor,map_smul,Wick.scaleBy_letter,smul_comm]
  · simp only [reflFactor,map_smul,map_sum,Wick.scaleBy_letter,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm (Wick.unit a s (Letter.gluino ds α).weight)]
    congr 1
    exact smul_comm ..

theorem mirror_scale (a s : ℝ) (μ : Fin 4) (P : Raw) :
    scaleBy a s (refl μ P) = refl μ (scaleBy a s P) := by
  induction P using by_letters with
  | one => rw [refl_one,map_one,refl_one]
  | cons x Q ih =>
    rw [refl_mul,map_mul,ih,refl_ι,mirror_unit,map_mul,refl_mul,Wick.scaleBy_letter,
      map_smulₛₗ,refl_ι]
    simp [Wick.unit]
  | add P Q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | smul c P hp => rw [map_smulₛₗ,map_smul,map_smul,map_smulₛₗ,hp]

theorem mirror_constant (μ : Fin 4) (P : Raw) :
    constant (refl μ P) = star (constant P) := by
  induction P using by_letters with
  | one => rw [refl_one,map_one,star_one]
  | cons x Q _ =>
    rw [refl_mul,map_mul,mirror_letter]
    simp only [form,map_sum,map_smul,map_mul,Wick.constant,FreeAlgebra.lift_ι_apply,
      zero_mul,smul_zero,Finset.sum_const_zero,mul_zero,star_zero]
  | add P Q hp hq => rw [map_add,map_add,map_add,star_add,hp,hq]
  | smul c P hp => rw [map_smulₛₗ,map_smul,map_smul,hp,smul_eq_mul,smul_eq_mul,star_mul']; rfl

theorem mirror_clean (μ : Fin 4) (P : Raw) :
    clean (refl μ P) = refl μ (clean P) := by
  rw [Wick.clean_apply,Wick.clean_apply,map_sub,map_smulₛₗ,refl_one,mirror_constant]; rfl

theorem mirror_plain (a : ℝ) (μ : Fin 4) (P : Raw) :
    plainAt a (refl μ P) = refl μ (plainAt a P) := by
  rw [plain_apply,mirror_scale,mirror_wick,mirror_clean,mirror_scale,plain_apply]

theorem mirror_scalar (a : ℝ) (μ : Fin 4) (P : Raw) :
    unitAt a (refl μ P) = star (unitAt a P) := by
  rw [unit_apply,mirror_scale,mirror_wick,mirror_constant,unit_apply]

end ExactContacts
