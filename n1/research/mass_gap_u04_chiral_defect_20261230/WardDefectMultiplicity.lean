import XuGap.WardDefectNull
import XuGap.WardDefectFloor

/-!
# Every massless null direction gives a massive level exactly at m
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.WardDefect

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem diagonal_count (v : I → ℂ) :
    missing (Matrix.diagonal v) = (Finset.univ.filter fun i => v i = 0).card := by
  classical
  rw [missing, Matrix.rank_diagonal,← Fintype.card_subtype_compl (fun i => v i ≠ 0),
    Fintype.card_subtype]
  simp only [ne_eq,not_not]

theorem bottom_rank (A B : Matrix I I ℂ) {x y : ℝ}
    (h : Aᴴ*A = (x:ℂ) • (1 : Matrix I I ℂ) + (y:ℂ) • (Bᴴ*B)) :
    missing B ≤ (Finset.univ.filter fun i => levels A i = x).card := by
  let v := fun i => (levels A i:ℂ) - (x:ℂ)
  have he : Matrix.diagonal v = (frame A)ᴴ * (Aᴴ*A - (x:ℂ) • 1) * frame A := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
        frame_unit, Matrix.mul_assoc,apply_frame,← Matrix.mul_assoc,frame_unit,Matrix.one_mul,
        Matrix.smul_one_eq_diagonal,Matrix.diagonal_sub]
  have hr : (Matrix.diagonal v).rank ≤ B.rank := by
    rw [he,h,add_sub_cancel_left,← Matrix.smul_mul]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_right _ _))
  have hle : missing B ≤ missing (Matrix.diagonal v) := Nat.sub_le_sub_left hr _
  rw [diagonal_count] at hle
  simpa only [v,sub_eq_zero, Complex.ofReal_inj] using hle

variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (m : ℝ)

theorem mass_count (hu : gaugeDensity β U ≠ 0) (hm : 0 ≤ m) :
    missing (kernel U 0) ≤ (Finset.univ.filter fun i => singular (kernel U m) i = m).card := by
  apply (bottom_rank _ _ (mass_gram β U m hu)).trans
  apply Finset.card_le_card
  intro i hi
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, by rw [singular,(Finset.mem_filter.mp hi).2,Real.sqrt_sq hm]⟩

#print axioms XuGap.WardDefect.diagonal_count
#print axioms XuGap.WardDefect.bottom_rank
#print axioms XuGap.WardDefect.mass_count

end XuGap.WardDefect
