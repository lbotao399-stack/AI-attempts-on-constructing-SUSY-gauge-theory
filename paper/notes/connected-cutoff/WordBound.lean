import WordInduction

/-! # Weighted estimate at every order with arbitrary common spectator insertions -/
namespace Paper.Occupied
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)
    (d : (Lattice N × Bool) × Fin 3 → ℝ)

theorem pairedReading_bound (hu : Regular U) (B : ℝ)
    (hB : ∀ v, (pairWeight d v * ‖pairedReading cut U v 1‖)^2 ≤ B^2)
    (v : List ((Lattice N × Bool) × Fin 3)) (w : List (Component N)) :
    (pairWeight d v * spinWeight d w * ‖pairedReading cut U v (word w)‖)^2 ≤
      (w.length.factorial:ℝ) * B^2 := by
  induction w using (measure (List.length (α:=Component N))).wf.induction generalizing v with
  | h w ih =>
    induction w using List.reverseRecOn with
    | nil => simpa [spinWeight,word] using hB v
    | append_singleton w r _ =>
      have h := pairedReading_step cut U d v w hu (spinColour r) B (by
        intro v' w' hw
        have hlt : w'.length < (w++[r]).length := by simp; omega
        have hlen : w'.length = w.length - 1 := by omega
        exact (ih w' hlt v').trans (by rw [hlen]))
      have hs : spinWeight d (w++[r]) = spinWeight d w * d (spinColour r) := by
        simp [spinWeight]
      rw [hs,word_append,word_single,List.length_append,List.length_singleton,mul_pow]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) h
      rcases spinColour_cases r with e|e
      · conv_lhs => rw [e]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · conv_lhs => rw [e]
        exact le_add_of_nonneg_left (sq_nonneg _)

theorem pairedReading_abs (hu : Regular U) (B : ℝ) (hb : 0 ≤ B)
    (hB : ∀ v, pairWeight d v * ‖pairedReading cut U v 1‖ ≤ B)
    (v : List ((Lattice N × Bool) × Fin 3)) (w : List (Component N)) :
    pairWeight d v * spinWeight d w * ‖pairedReading cut U v (word w)‖ ≤
      Real.sqrt w.length.factorial * B := by
  have ha := pairedReading_bound cut U d hu B
    (fun v => pow_le_pow_left₀ (by unfold pairWeight; positivity) (hB v) 2) v w
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity)]
  exact ha

end
end Paper.Occupied
