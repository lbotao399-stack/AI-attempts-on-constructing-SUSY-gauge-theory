import WordWeights

/-! # Reduction of arbitrary open gluinos to positive paired insertions

No invertibility is required. In particular the argument still works
when the vacuum Pfaffian, a principal minor, or a local weight vanishes. -/
namespace Paper.Occupied
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)
    (d : (Lattice N × Bool) × Fin 3 → ℝ)
    (v : List ((Lattice N × Bool) × Fin 3)) (w : List (Component N))

private theorem spinMate_map_twice :
    (w.map spinMate).map spinMate = w := by
  simp only [List.map_map,Function.comp_def,spinMate_twice,List.map_id_fun',id_eq]

theorem pairedReading_step (hu : Regular U) (q : (Lattice N × Bool) × Fin 3)
    (B : ℝ)
    (ih : ∀ (v' : List ((Lattice N × Bool) × Fin 3)) (w' : List (Component N)),
      w'.length+1 = w.length →
      (pairWeight d v' * spinWeight d w' * ‖pairedReading cut U v' (word w')‖)^2 ≤
        ((w.length-1).factorial:ℝ) * B^2) :
    let A := pairedReading cut U v
    (pairWeight d v * (spinWeight d w * d q))^2 *
      (‖A (word w * gen (colourLeft q))‖^2 + ‖A (word w * gen (colourRight q))‖^2) ≤
      (↑(w.length+1).factorial : ℝ) * B^2 := by
  intro A
  let t := (pairWeight d v * (spinWeight d w * d q))^2
  let C := ((w.length-1).factorial:ℝ) * B^2
  rw [← pairedReading_squares cut U v hu]
  change t * _ ≤ _
  by_cases ht : t = 0
  · rw [ht,zero_mul]
    positivity
  have hp : 0 < t := lt_of_le_of_ne (sq_nonneg _) (Ne.symm ht)
  refine le_trans ?_ (exchange_factorial w.length B)
  rw [← le_div_iff₀' hp,add_div, mul_div_assoc (w.length:ℝ)]
  have hz : (w.map spinMate).length = w.length := List.length_map _
  have h := exchange_last_bound A (pairedReading_exchange cut U v) w (w.map spinMate)
    (colourLeft q) (colourRight q) (B:=C / t)
  rw [hz] at h
  apply h
  · intro a p b he
    apply (le_div_iff₀' hp).mpr
    have hl : (a++b).length+1 = w.length := by simp [he,add_assoc]
    have hm : ((a++b).map spinMate).length+1 = w.length := by rw [List.length_map,hl]
    dsimp only [A,t]
    rw [word_last_pair, mul_assoc (colourPair q),pairedReading_append,he,
      mate_extraction_paired]
    exact weight_exchange_first d v q a b p (ih v _ hl) (ih _ _ hm)
  · intro a p b he
    apply (le_div_iff₀' hp).mpr
    have hl : (a++b).length+1 = w.length := by
      rw [← hz,he]
      simp [add_assoc]
    have hm : ((a++b).map spinMate).length+1 = w.length := by rw [List.length_map,hl]
    have hback : w = (a++p::b).map spinMate := by rw [← he,spinMate_map_twice]
    dsimp only [A,t]
    rw [word_last_pair,pairedReading_append,hback,spinWeight_mate,mate_extraction_paired]
    exact weight_exchange_second d v q a b p (ih _ _ hl) (ih _ _ hm)

end
end Paper.Occupied
