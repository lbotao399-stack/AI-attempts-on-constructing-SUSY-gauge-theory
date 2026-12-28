import SignalBound

/-!
# Two complementary tests force an opposite lower bound
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Submodule Module
open XuGap.ActualFiniteSU2OverlapU01 (Op Config Site)
variable {n : ℕ} [NeZero n] {F M : Op n} {ε B δ : ℝ} {k : ℕ}

omit [NeZero n] in
theorem opposite_entry (F : Op n) (hf : Fᴴ=F) (p w : Fields n)
    (hp : p ∈ physicalPlus n) :
    ⟪p,bandDirac F w⟫_ℂ = ⟪onFields F p,w⟫_ℂ := by
  have q (x : Fields n) : ⟪p,plusProjection n x⟫_ℂ = ⟪p,x⟫_ℂ := by
    change ⟪p,((physicalPlus n).orthogonalProjection x : Fields n)⟫_ℂ = _
    rw [←(physicalPlus n).inner_orthogonalProjection_left_eq_right,
      orthogonalProjection_eq_self_iff.mpr hp]
  rw [literal_dirac,inner_add_right,inner_sub_right,q,q,sub_self,add_zero,
    onFields_star,hf]

def smallShift (ε t : ℝ) : Prop :=
  0 < ε ∧ ε ≤ 1/4 ∧ 0 ≤ t ∧ t ≤ 1/1024 ∧ 12*(ε+32*t)*t ≤ ε

theorem absorb_shift {t a b u y : ℝ} (s : smallShift ε t)
    (hu : 0 ≤ u) (hy : 0 ≤ y) (tri : u ≤ a+b)
    (hi : b ≤ 6*(y+t*u)) (lo : ε*a ≤ 32*(y+t*b)) :
    ε/96*u ≤ y := by
  obtain ⟨he,hε,ht,ht',hs⟩ := s
  have h : ε+32*t ≤ 1 := by linarith
  linarith only [mul_le_mul_of_nonneg_left tri he.le,
    mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ ε+32*t),
    lo,mul_le_mul_of_nonneg_right hs hu,mul_le_mul_of_nonneg_right h hy,hy]

theorem shift_possible (C : ℝ) (hC : 0 ≤ C) :
    ∃ ε : ℝ, smallShift ε (C*ε) := by
  let ε := (1024*(1+C)^2)⁻¹
  have hp : 0 < ε := by unfold ε; positivity
  have id : 1024*(1+C)^2*ε = 1 := mul_inv_cancel₀ (by positivity)
  have a : 1024*ε ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg C) hp.le]
  have b : C*ε ≤ 1/1024 := by nlinarith [mul_nonneg (sq_nonneg C) hp.le]
  refine ⟨ε,hp,by linarith,mul_nonneg hC hp.le,b,?_⟩
  have u : 12*(1+32*C)*C*ε ≤ 1 := by
    nlinarith [mul_nonneg (sq_nonneg C) hp.le]
  linarith only [mul_le_mul_of_nonneg_right u hp.le]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.opposite_entry
#print axioms XuGap.MagneticGrid.absorb_shift
#print axioms XuGap.MagneticGrid.shift_possible
