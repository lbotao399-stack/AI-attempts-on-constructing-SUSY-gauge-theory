import CriticalLine

/-! Two unrestricted lines. Their indices may be chosen after all heights
have been read. Every product here uses one configuration. -/

noncomputable section
open Finset
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1500000

variable {d : ℕ} {α τ : Type*} [DecidableEq τ]

/-- Weight every line except the two indicated positions. -/
def outsideTwo (w : Fin d → α → ℝ) (e : Fin d × Fin d) (f : Fin d → α) : ℝ :=
  ∏ j ∈ (univ.erase e.1).erase e.2, w j (f j)

/-- The value after grouping, including cancellation within each cell. -/
def groupedValue (s : Finset α) (cell : (Fin d → α) → τ)
    (g : (Fin d → α) → ℂ) (x : Fin d → α → ℂ) (b : τ) : ℂ :=
  ∑ f ∈ Fintype.piFinset (fun _ : Fin d => s) with cell f = b, g f * ∏ i, x i (f i)

theorem two_lines (s : Finset α) (w : Fin d → α → ℝ) (x : Fin d → α → ℂ)
    (e : Fin d × Fin d) (he : e.1 ≠ e.2) {B : ℝ}
    (hn : ∀ i, ∀ c ∈ s, 0 ≤ w i c)
    (hb : ∀ i, (∑ c ∈ s, w i c * ‖x i c‖) ≤ B) :
    (∑ f ∈ Fintype.piFinset (fun _ : Fin d => s),
      outsideTwo w e f * (∏ i, ‖x i (f i)‖)) ≤
      (∑ c ∈ s, ‖x e.1 c‖) * (∑ c ∈ s, ‖x e.2 c‖) * B ^ (d - 2) := by
  let F := fun (i : Fin d) (c : α) =>
    if i = e.1 ∨ i = e.2 then ‖x i c‖ else w i c * ‖x i c‖
  have hj : e.2 ∈ univ.erase e.1 := mem_erase.mpr ⟨he.symm,mem_univ _⟩
  have q (f : Fin d → α) :
      outsideTwo w e f * (∏ i, ‖x i (f i)‖) = ∏ i, F i (f i) := by
    unfold outsideTwo
    rw [← mul_prod_erase _ (fun i => ‖x i (f i)‖) (mem_univ e.1),
        ← mul_prod_erase _ (fun i => ‖x i (f i)‖) hj,
        ← mul_prod_erase _ (fun i => F i (f i)) (mem_univ e.1),
        ← mul_prod_erase _ (fun i => F i (f i)) hj]
    have hr : (∏ i ∈ (univ.erase e.1).erase e.2, F i (f i)) =
        (∏ i ∈ (univ.erase e.1).erase e.2, w i (f i)) *
        (∏ i ∈ (univ.erase e.1).erase e.2, ‖x i (f i)‖) := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro i hi
      obtain ⟨a,b⟩ := mem_erase.mp hi
      simp [F,a,(mem_erase.mp b).1]
    rw [hr,show F e.1 (f e.1) = ‖x e.1 (f e.1)‖ by simp [F],
      show F e.2 (f e.2) = ‖x e.2 (f e.2)‖ by simp [F]]
    ring
  simp_rw [q]
  rw [sum_prod_piFinset s F,← mul_prod_erase _ _ (mem_univ e.1),← mul_prod_erase _ _ hj,
    show (∑ c ∈ s, F e.1 c) = ∑ c ∈ s, ‖x e.1 c‖ by simp [F],
    show (∑ c ∈ s, F e.2 c) = ∑ c ∈ s, ‖x e.2 c‖ by simp [F],← mul_assoc]
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _))
  calc
    _ ≤ ∏ _i ∈ (univ.erase e.1).erase e.2, B := by
      apply prod_le_prod
      · intro i _
        apply sum_nonneg
        intro c hc
        dsimp [F]
        split
        · exact norm_nonneg _
        · exact mul_nonneg (hn i c hc) (norm_nonneg _)
      intro i hi
      obtain ⟨a,b⟩ := mem_erase.mp hi
      simpa [F,a,(mem_erase.mp b).1] using hb i
    _ = _ := by rw [prod_const,card_erase_of_mem hj,card_erase_of_mem (mem_univ _),
                    card_univ,Fintype.card_fin,Nat.sub_sub]

theorem adaptive_cells (s : Finset α) (t : Finset τ) (cell : (Fin d → α) → τ)
    (g : (Fin d → α) → ℂ) (x : Fin d → α → ℂ) (w : Fin d → α → ℝ)
    (I : Finset (Fin d × Fin d)) (hi : ∀ e ∈ I, e.1 ≠ e.2)
    {W B : ℝ} (hW : 0 ≤ W)
    (hn : ∀ i, ∀ c ∈ s, 0 ≤ w i c)
    (hb : ∀ i, (∑ c ∈ s, w i c * ‖x i c‖) ≤ B)
    (hc : ∀ f ∈ Fintype.piFinset (fun _ : Fin d => s), cell f ∈ t)
    (hg : ∀ f ∈ Fintype.piFinset (fun _ : Fin d => s),
        ‖g f‖ ≤ W * ∑ e ∈ I, outsideTwo w e f) :
    (∑ b ∈ t, ‖groupedValue s cell g x b‖) ≤
      W * ∑ e ∈ I, (∑ c ∈ s, ‖x e.1 c‖) * (∑ c ∈ s, ‖x e.2 c‖) * B^(d-2) := by
  let S := Fintype.piFinset (fun _ : Fin d => s)
  calc
    _ ≤ ∑ b ∈ t, ∑ f ∈ S with cell f = b, ‖g f * ∏ i, x i (f i)‖ :=
      sum_le_sum fun _ _ => norm_sum_le _ _
    _ = ∑ f ∈ S, ‖g f * ∏ i, x i (f i)‖ := sum_fiberwise_of_maps_to hc _
    _ ≤ W * ∑ f ∈ S, ∑ e ∈ I, outsideTwo w e f * (∏ i, ‖x i (f i)‖) := by
      rw [mul_sum]
      apply sum_le_sum
      intro f hf
      rw [norm_mul,norm_prod,← sum_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hg f hf) (prod_nonneg fun _ _ => norm_nonneg _)
    _ ≤ _ := by
      rw [sum_comm (s := S)]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun e he =>
        two_lines s w x e (hi e he) hn hb) hW

#print axioms XuGap.PositiveHistory.two_lines
#print axioms XuGap.PositiveHistory.adaptive_cells

end XuGap.PositiveHistory
