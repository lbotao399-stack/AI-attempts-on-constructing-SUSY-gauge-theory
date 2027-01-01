import TargetCellBounds.Slide
import TargetCellBounds.TestJets

/-! A bound on an enlarged fundamental box controls all independently translated boxes at that period. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap

variable {k : ℕ} {l : Fin k → Paper.Field} {r : Regulator}
  {c : SU2 → ℝ} {s : Fin k → Orders} {u : Factors k}


theorem wrap_uniform {B C : ℝ} {s : Fin k → Orders}
    (h : ∀ u : Factors k, InBox u (fun _ => cube (lengthOf r+B)) →
      ‖physicalWord r c l (fun i => u i)‖ ≤ C * ∏ i, jets (s i) (u i))
    (x : Fin k → Space) (hu : InBox u (fun i => boxAt (x i) B)) :
    ‖physicalWord r c l (fun i => u i)‖ ≤ C * ∏ i, jets (s i) (u i) := by
  have hd : 0 < lengthOf r := mul_pos (by positivity) r.positive
  choose n hn using fun i => slide_in hd (x := x i) (B := B) (f := u i) (hu i)
  let v : Factors k := fun i => slide (lengthOf r) (n i) (u i)
  have e : (fun i => (v i : Space → ℂ)) =
      fun i y => u i (moveBy (lengthOf r) (n i) y) :=
    funext fun i => funext (slide_apply _ _ _)
  have he := h v hn
  rw [e,physical_translate_norm r c l (fun i => u i) n] at he
  simpa only [v,slide,jet_shift] using he

theorem wrap_weighted {B C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : Factors k, InBox u (fun _ => cube (lengthOf r+B)) →
      ‖physicalWord r c l (fun i => u i)‖ ≤ C * ∏ i, gauge (s i) (u i)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : Fin k → Space) (u : Factors k),
      InBox u (fun i => boxAt (x i) B) →
      ‖physicalWord r c l (fun i => u i)‖ ≤ A * ∏ i, jets (s i) (u i) := by
  obtain ⟨L,hL,hl⟩ := box_gauges (k := k) (fun _ => cube_compact (lengthOf r+B)) s
  refine ⟨C*L,mul_nonneg hC hL,fun x u hu => wrap_uniform ?_ x hu⟩
  intro v hv
  rw [mul_assoc]
  exact (h v hv).trans (mul_le_mul_of_nonneg_left (hl v hv) hC)

end
end TargetReconstruction.Cells
