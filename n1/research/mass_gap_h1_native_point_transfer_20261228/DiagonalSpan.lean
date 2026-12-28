import D4Bridge.QuadraticCover

/-! Polarization for a family of complex sesquilinear forms, including non-Hermitian forms. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {X : Type} [AddCommGroup X] [Module ℂ X]
theorem diagonal_translate (P : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ) (x a : X) (t : ℂ) :
    P (x + t • a) (x + t • a) + P (x - t • a) (x - t • a) -
    (P x x + P x x) = 2 * conj t * t * P a a := by
  simp only [map_add,map_sub,map_smulₛₗ,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,map_smul,RingHom.id_apply,smul_eq_mul]
  ring

theorem diagonal_polarize {G : Type} (P : G → X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ)
    (U : Submodule ℂ (G → ℂ)) (h : ∀ x, (fun g => P g x x) ∈ U) (a b : X) :
    (fun g => P g a b) ∈ U := by
  let q := fun x g => P g x x
  have pol :
      (4 : ℂ) • (fun g => P g a b) =
        (q (a+b) - q (a-b)) - Complex.I •
          (q (a+Complex.I • b) - q (a-Complex.I • b)) := by
    funext g
    simp only [q, Pi.sub_apply, Pi.smul_apply, map_add, map_sub, map_smulₛₗ,
      LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,map_smul,RingHom.id_apply,smul_eq_mul,
      Complex.conj_I]
    linear_combination 2 * (P g a b - P g b a) * Complex.I_sq
  apply (U.smul_mem_iff (show (4:ℂ) ≠ 0 by norm_num)).mp
  rw [pol]
  exact U.sub_mem (U.sub_mem (h _) (h _)) (U.smul_mem _ (U.sub_mem (h _) (h _)))

#print axioms XuGap.NativeSchwartz.diagonal_translate
#print axioms XuGap.NativeSchwartz.diagonal_polarize
end XuGap.NativeSchwartz
