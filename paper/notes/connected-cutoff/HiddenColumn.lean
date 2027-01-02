import HiddenLimit

/-! # The same finite-volume bound with arbitrary ordered columns
under absolute values, allowing zeros and cancellations. -/

namespace Paper.Occupied
open ConnectedCutoff MeasureTheory
noncomputable section
variable {N : ℕ+} {t β : ℝ} {w : SU2 → ℝ} {k : ℕ}

theorem hiddenColumn_law (ht : 0 < t) (hu : 3*t ≤ 2) (hβ : 0 ≤ β) (hw : IsCutoff w)
    (hl : ∀ a, size a ≤ 4*t → w 1/2 ≤ w a ∧ w a ≤ 2*w 1)
    (x : Fin k → Lattice N) (l : Fin k → Field) (Z : Matrix Field Field ℂ) :
    (1 + ((1/4)*Real.exp (-8*β*t^2))^6)^(N.val^4) *
      (∫ U in collar N t, ‖ConnectedCutoff.reading β w (column x l Z) U‖ ∂gaugeMeasure (N*2)) ≤
      ∫ U, ‖ConnectedCutoff.reading β w (column x l Z) U‖ ∂gaugeMeasure (N*2) := by
  have he : (fun U => ‖ConnectedCutoff.reading β w (column x l Z) U‖) =
      fun U => wilsonWeight β w U * ‖hiddenInsertion (opposite N) (column x l Z) U‖ := by
    funext U
    rw [hiddenInsertion_reading _ β hw,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ wilsonWeight β w U from (wilsonFamily N β hw).nonneg U)]
  have hf := (ConnectedCutoff.finite (β:=β) hw (column_tame x l Z)).norm
  rw [he]
  apply hidden_law ht hu hβ hw hl _ (fun _ => norm_nonneg _)
  · rw [← he]
    exact hf
  · intro U V h
    exact congrArg _ (hiddenInsertion_column (opposite N) x l Z h)

end
end Paper.Occupied
