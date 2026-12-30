import SelectedSector.CoverRate

/-! Vacuum energy §1, first bracket. The index includes winding
terms of every degree. Only the equal-lift terms are cancelled.
The inputs are the two actual sums and a spare cover exponent. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {E : Type*} [NormedAddCommGroup E] {x y : E}
    {i s : ℕ} {r : ℕ → ℕ} {P : Plateaus} {a B : ℝ}

def coverRead (n r : ℕ) (a B : ℝ) (x y : E) : Prop :=
  ∃ (ι : Type) (u v : ι → E) (k : ι → ℕ) (C : ℝ), HasSum u x ∧ HasSum v y ∧
    (∀ j, u j ≠ v j → windingPath n r (k j)) ∧
    HasSum (fun j => Real.exp (a*k j) * (‖u j‖+‖v j‖)) C ∧ C ≤ B

theorem coverRead.bound (step : ∀ t, r (t+1) ≤ 2*r t)
    (ha : 0 ≤ a) (h : coverRead (P.sites i s) (r s) a B x y) :
    dist x y ≤ B * Real.exp (-(a*((P.sites i 0:ℝ)/(2*r 0+1:ℝ))*((P.L₁:ℝ)/2)^s)) := by
  obtain ⟨ι,u,v,k,C,hx,hy,lifted,hs,hC⟩ := h
  rw [dist_eq_norm,mul_comm B]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hC (Real.exp_pos _).le)
  refine (hx.sub hy).norm_le_of_bounded (hs.mul_left _) fun j => ?_
  by_cases e : u j = v j
  · rw [e,sub_self,norm_zero]
    positivity
  rw [←mul_assoc]
  exact (norm_sub_le _ _).trans (le_mul_of_one_le_left (by positivity)
    (cover_exponent step ha (lifted j e)))

#print axioms XuGap.SelectedSector.coverRead
#print axioms XuGap.SelectedSector.coverRead.bound
end XuGap.SelectedSector
