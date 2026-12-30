import XuGap.SeaResolved

/-!
# Summing absolute entries with one evolved endpoint

Orthogonality is used separately before summing the lengths of the
complete singular spaces. No supremum of the evolved row is taken.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] (U : Config n) {β m : ℝ} (ha : gaugeDensity β U ≠ 0)
    (H : Heights (square U)) (u v : Slot n → ℂ)

include ha

theorem both_rows (G : Op n) (hc : ∀ x, H.P x * G = G * H.P x) (x : ℝ) :
    entry U H u v G x = ((u ᵥ* G) ᵥ* H.P x) ⬝ᵥ dualRow (v ᵥ* H.P x) := by
  have h := slice_both H G u (dualRow v) hc x x
  rw [if_pos rfl,dual_project (fibre_charge U ha H x)] at h
  rw [entry,← h,slice,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,hc,
    ← Matrix.vecMul_vecMul]

theorem absolute_total (G : Op n) (hc : ∀ x, H.P x * G = G * H.P x) :
    ∑ x ∈ H.points, ‖entry U H u v G x‖ ≤ len (u ᵥ* G) * len v := by
  refine le_trans ?_ (Window.sum_endpoint H.points
    (fun x => len ((u ᵥ* G) ᵥ* H.P x)) (fun x => len (v ᵥ* H.P x))
      (ends_sum U H _).le (ends_sum U H _).le (len_nonneg _) (len_nonneg _))
  apply Finset.sum_le_sum
  intro x _
  rw [both_rows U ha H u v G hc]
  simpa only [dual_len] using dot_len ((u ᵥ* G) ᵥ* H.P x) (dualRow (v ᵥ* H.P x))

theorem contact_total :
    ∑ x ∈ H.points, ‖entry U H u v 1 x‖ ≤ len u * len v := by
  simpa only [Matrix.vecMul_one] using
    absolute_total U ha H u v 1 (fun x => by rw [mul_one,one_mul])

theorem green_total (hm : 0 < m) :
    ∑ x ∈ H.points, ‖entry U H u v (green U m) x‖ ≤
      len (u ᵥ* green U m) * len v :=
  absolute_total U ha H u v _ (fibre_green U ha H hm)

#print axioms XuGap.Measured.Sea.both_rows
#print axioms XuGap.Measured.Sea.absolute_total
#print axioms XuGap.Measured.Sea.contact_total
#print axioms XuGap.Measured.Sea.green_total

end XuGap.Measured.Sea
