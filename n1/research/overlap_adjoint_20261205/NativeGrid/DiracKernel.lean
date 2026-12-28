import DiracBlocks

/-!
# Exact kernel of the signed, transported Dirac operator
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Module Submodule
open XuGap.ActualFiniteSU2OverlapU01 (Config Op)
variable {n : ℕ} {F : Op n} {c : ℝ}

theorem kills_missing
    (p : ∀ u, ((occupied F).orthogonalProjection u : Fields n) = onFields F u)
    (u : Fields n) (h : u ∈ missing F) : bandDirac F u = 0 := by
  obtain ⟨a,b⟩ := (missing_iff _ p u).mp h
  exact norm_eq_zero.mp (by rw [band_plus F u b,a,norm_zero])

theorem exact_kernel
    (p : ∀ u, ((occupied F).orthogonalProjection u : Fields n) = onFields F u)
    (hc : 0 < c) (h : ∀ u ∈ (missing F)ᗮ, c*‖u‖ ≤ ‖bandDirac F u‖) :
    LinearMap.ker (bandDirac F) = missing F := by
  apply le_antisymm
  · intro u hu
    have e := h _ ((missing F).sub_orthogonalProjection_mem_orthogonal u)
    rw [map_sub,LinearMap.mem_ker.mp hu,
      kills_missing p _ ((missing F).orthogonalProjection u).property,sub_zero,norm_zero] at e
    have a := nonpos_of_mul_nonpos_right e hc
    have b := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm a (norm_nonneg _)))
    exact orthogonalProjection_eq_self_iff.mp b.symm
  · exact fun u hu => LinearMap.mem_ker.mpr (kills_missing p u hu)

variable [NeZero n] {K : ℕ} {U : Config n} {B : ℝ}

theorem dirac_estimates (s : Selection) (g : ready s B n K) (d : Band U B)
    (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) :
    LinearMap.ker (bandDirac d.F) = missing d.F ∧
    (∀ u ∈ (missing d.F)ᗮ, s.ε/(192*n) * ‖u‖ ≤ ‖bandDirac d.F u‖) ∧
    (∀ y ∈ (physicalPlus n)ᗮ, s.ε/(96*n) * ‖y‖ ≤ ‖y - onFields d.F y‖) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have he := s.shift.1
  have hc : 0 < s.ε/(192*n) := by positivity
  have m : s.ε/(192*n) ≤ s.ε/(96*n) := by gcongr; norm_num
  have proj := (band_graph d).1
  have a := (native_pair s g d q).2.2.2.2.2.1
  have b := (band_estimates s g d q).2.2
  have e := full_floor proj hc.le a
    (fun y hy => (mul_le_mul_of_nonneg_right m (norm_nonneg y)).trans (b y hy))
  exact ⟨exact_kernel proj hc e,e,b⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.kills_missing
#print axioms XuGap.MagneticGrid.exact_kernel
#print axioms XuGap.MagneticGrid.dirac_estimates
