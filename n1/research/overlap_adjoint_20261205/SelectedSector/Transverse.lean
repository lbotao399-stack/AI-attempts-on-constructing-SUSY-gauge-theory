import SelectedSector.MassShell
import Mathlib.Analysis.InnerProductSpace.Projection

/-! For a nonzero spinor the zero hyperplane of the associated
positive null momentum is contained in a transverse plane on the
future cone. No lower mass or isolation of the origin is used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


theorem transverse_unit (w : Spatial) : ∃ n : Spatial, ‖n‖ = 1 ∧ ⟪w,n⟫_ℝ = 0 := by
  let f : Spatial →ₗ[ℝ] ℝ := (innerSL ℝ w).toLinearMap
  have hn : ¬ Function.Injective f := by
    intro h
    have le := LinearMap.finrank_le_finrank_of_injective h
    simp [Spatial] at le
  obtain ⟨v,hv,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt LinearMap.ker_eq_bot.mp hn)
  refine ⟨‖v‖⁻¹ • v,?_,?_⟩
  · rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  · rw [real_inner_smul_right,show ⟪w,v⟫_ℝ = 0 from hv,mul_zero]

theorem on_transverse (p : FourMomentum) {u : WeylPair} (hu : u ≠ 0)
    (hf : ‖p.2‖ ≤ p.1) (hp : ⟪jointVector p,spinRay u⟫_ℝ = 0)
    {n : Spatial} (hn : ⟪(splitPosition (spinRay u)).2,n⟫_ℝ = 0) :
    ⟪p.2,n⟫_ℝ = 0 := by
  have ht := spinRay_pos hu
  have hc : p.1 = ‖p.2‖ := by
    have he := spin_lower p u
    rw [hp] at he
    exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right he ht)) hf
  rw [real_inner_comm,jointVector_pair] at hp
  let w := (splitPosition (spinRay u)).2
  change spinRay u 0 * p.1 + ⟪w,p.2⟫_ℝ = 0 at hp
  have hz : ‖p.1 • w + spinRay u 0 • p.2‖ ^ 2 = 0 := by
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,
      show ‖w‖ = spinRay u 0 from spin_space_norm u,← hc]
    linear_combination 2 * p.1 * spinRay u 0 * hp
  have he := congrArg (fun x : Spatial => ⟪x,n⟫_ℝ) (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
  simp only [inner_add_left,real_inner_smul_left,show ⟪w,n⟫_ℝ = 0 from hn,
    mul_zero,zero_add,inner_zero_left] at he
  exact (mul_eq_zero.mp he).resolve_left ht.ne'

#print axioms XuGap.SelectedSector.transverse_unit
#print axioms XuGap.SelectedSector.on_transverse
end XuGap.SelectedSector
