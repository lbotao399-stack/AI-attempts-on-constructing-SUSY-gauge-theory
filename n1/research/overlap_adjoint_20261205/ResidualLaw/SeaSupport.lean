import ResidualLaw.SeaInnerLine

/-! A marked position may vary with the assignment. Bound the value
by removing all qualifying entries at once, with the same grouping
and multiplier on both sides of the resulting identity. -/
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure ActualFiniteSU2OverlapU01 PositiveHistory
open OriginalMeasure.Occupied hiding heights
set_option maxHeartbeats 3800000
set_option maxRecDepth 6100
variable {Ω τ : Type*} [MeasurableSpace Ω] [DecidableEq τ]
    {s : ActualU1ResidualStage} {d : ℕ} {L θ : ℝ}

open Overlap.SeaMass

theorem sea_supported_resolution (H : Finset ℝ) (t : Finset τ)
    (cell : (Fin d → ℝ) → τ) (w : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ → ℂ)
    (q : ℝ) (mark : Fin d → Prop) {B E W : ℝ} (hW : 0 ≤ W) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (hc : ∀ f ∈ Fintype.piFinset (fun _ : Fin d => H), cell f ∈ t)
    (hw : ∀ f ∈ Fintype.piFinset (fun _ : Fin d => H), ‖w f‖ ≤ W)
    (support : ∀ f ∈ Fintype.piFinset (fun _ : Fin d => H), w f ≠ 0 →
      ∃ i, mark i ∧ f i ≤ q)
    (full : ∀ i, (∑ c ∈ H, ‖x i c‖) ≤ B)
    (bound : ∀ i, mark i → (∑ c ∈ H with c ≤ q, ‖x i c‖) ≤ E) :
    (∑ b ∈ t, ‖∑ f ∈ Fintype.piFinset (fun _ : Fin d => H) with cell f = b,
      w f * (∏ i, x i (f i))‖) ≤ W * ((d:ℝ) * E * B^(d-1)) := by
  classical
  let y := fun i c => if mark i ∧ c ≤ q then (0:ℂ) else x i c
  have cap (i) : (∑ c ∈ H, ‖y i c‖) ≤ B := by
    refine le_trans ?_ (full i)
    refine sum_le_sum fun c _ => ?_
    unfold y
    split <;> simp
  have small (i) : price H x y i ≤ E := by
    by_cases h : mark i
    · simpa [price,y,h,sum_filter,apply_ite norm,sub_ite] using bound i h
    · simpa [price,y,h] using hE
  have total : ∑ i, price H x y i ≤ (d:ℝ)*E := by
    simpa using (sum_le_sum (s:=univ) (fun i _ => small i))
  refine le_trans ?_ ((resolution_cost H t cell w x y W hc hw).trans
    (mul_le_mul_of_nonneg_left ((single_envelope H x y full cap).trans
      (mul_le_mul_of_nonneg_right total (pow_nonneg hB _))) hW))
  apply le_of_eq
  refine sum_congr rfl fun b _ => congrArg norm (sum_congr rfl ?_)
  intro f hf
  by_cases h : w f = 0
  · simp [h]
  obtain ⟨i,hi,hq⟩ := support f (mem_filter.mp hf).1 h
  have hy : (∏ j, y j (f j)) = 0 := prod_eq_zero (mem_univ i) (if_pos ⟨hi,hq⟩)
  rw [hy,sub_zero]

#print axioms XuGap.sea_supported_resolution
end XuGap
