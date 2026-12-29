import SeaPairs

/-! One changed line. Each of the other lines uses just its own
absolute mass, with the original order on the chosen pairing. -/

noncomputable section
open Finset Overlap.SeaMass
namespace XuGap.PositiveHistory
set_option maxHeartbeats 900000

variable {d : ℕ}

def lineFactor (x y : Fin d → ℂ) (i j : Fin d) : ℂ :=
  if j = i then x j - y j else if j < i then y j else x j

theorem line_identity (x y : Fin d → ℂ) :
    (∏ j, x j) - ∏ j, y j = ∑ i, ∏ j, lineFactor x y i j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ y, Fin.sum_univ_succ,
      Fin.prod_univ_succ]
    have hs (i : Fin d) :
        (∏ j, lineFactor x y i.succ j) =
        y 0 * ∏ j, lineFactor (fun k => x k.succ) (fun k => y k.succ) i j := by
      rw [Fin.prod_univ_succ]
      simp [lineFactor, Ne.symm (Fin.succ_ne_zero i)]
    simp_rw [hs]
    rw [← mul_sum, ← ih]
    simp [lineFactor]
    ring

variable {α : Type*} (s : Finset α) (x y : Fin d → α → ℂ)

def atLine (i j : Fin d) (c : α) : ℝ :=
  ‖lineFactor (fun k => x k c) (fun k => y k c) i j‖

theorem single_cost {B : ℝ}
    (hx : ∀ j, ∑ c ∈ s, ‖x j c‖ ≤ B)
    (hy : ∀ j, ∑ c ∈ s, ‖y j c‖ ≤ B) (i : Fin d) :
    (∑ f ∈ Fintype.piFinset (fun _ : Fin d => s),
      ∏ j, atLine x y i j (f j)) ≤ price s x y i * B ^ (d-1) := by
  rw [sum_prod_piFinset s (atLine x y i), ← mul_prod_erase _ _ (mem_univ i)]
  have hi : ∑ c ∈ s, atLine x y i i c = price s x y i := by
    simp [atLine,lineFactor,price]
  rw [hi]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => norm_nonneg _)
  calc
    _ ≤ ∏ _j ∈ univ.erase i, B := by
      apply prod_le_prod (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
      intro j hj
      have n := (mem_erase.mp hj).1
      by_cases h : j < i
      · simpa [atLine,lineFactor,h,n] using hy j
      · simpa [atLine,lineFactor,h,n] using hx j
    _ = B ^ (d-1) := by simp

theorem single_envelope {B : ℝ}
    (hx : ∀ j, ∑ c ∈ s, ‖x j c‖ ≤ B)
    (hy : ∀ j, ∑ c ∈ s, ‖y j c‖ ≤ B) :
    summed s x y ≤ (∑ i, price s x y i) * B ^ (d-1) := by
  unfold summed
  have e (f : Fin d → α) :
      ‖(∏ i, x i (f i)) - ∏ i, y i (f i)‖ ≤
         ∑ i, ∏ j, atLine x y i j (f j) := by
    rw [line_identity (fun i => x i (f i)) (fun i => y i (f i))]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl ?_))
    intro i _
    rw [norm_prod]
    apply prod_congr rfl
    intro j _
    rfl
  refine (sum_le_sum fun f _ => e f).trans ?_
  rw [sum_comm, sum_mul]
  exact sum_le_sum fun i _ => single_cost _ _ _ hx hy i

#print axioms XuGap.PositiveHistory.line_identity
#print axioms XuGap.PositiveHistory.single_cost
#print axioms XuGap.PositiveHistory.single_envelope

end XuGap.PositiveHistory
