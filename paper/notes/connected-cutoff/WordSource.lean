import WordBound
import ChiralAxial

/-! # Positive source control of arbitrary open gluinos on one gauge background -/
namespace Paper.Occupied
open Function
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

theorem chiralMass_zero_le (hu : Regular U) (s : (Lattice N × Bool) × Fin 3 → ℝ)
    (hs : ∀ i, 0 ≤ s i) (v : List ((Lattice N × Bool) × Fin 3)) :
    chiralMass cut U 0 v ≤ chiralMass cut U s v := by
  refine chiral_source_induction
    (fun t => (∀ i, 0 ≤ t i) → chiralMass cut U 0 v ≤ chiralMass cut U t v)
    (fun _ => le_rfl) ?_ s hs hs
  intro t i z hz ih ht
  have hn : ∀ j, 0 ≤ update t i 0 j := by
    intro j
    by_cases he : j = i
    · simp [he]
    · rw [update_of_ne he]
      simpa only [update_of_ne he] using ht j
  rw [chiralMass_update]
  exact (ih hn).trans (le_add_of_nonneg_right (mul_nonneg hz
    (chiralMass_nonneg cut U _ _ hu hn)))

theorem chiralMass_weighted_le (hu : Regular U) (d : (Lattice N × Bool) × Fin 3 → ℝ)
    (v w : List ((Lattice N × Bool) × Fin 3)) :
    pairWeight d w * chiralMass cut U (fun i => d i ^ 2) (w++v) ≤
      chiralMass cut U (fun i => d i ^ 2) v := by
  induction w using List.reverseRecOn generalizing v with
  | nil => simp [pairWeight]
  | append_singleton w p ih =>
    rw [pairWeight_last,List.append_assoc,List.singleton_append,mul_right_comm,
      chiralMass_cons cut U _ v p]
    refine le_add_of_nonneg_of_le ?_ ?_
    · apply chiralMass_nonneg cut U _ _ hu
      intro i
      by_cases h : i = p
      · simp [h]
      · rw [update_of_ne h]
        exact sq_nonneg _
    · rw [mul_comm _ (d p ^ 2)]
      exact mul_le_mul_of_nonneg_left (ih (p::v)) (sq_nonneg _)

theorem pairedReading_source (hu : Regular U) (d : (Lattice N × Bool) × Fin 3 → ℝ)
    (v : List ((Lattice N × Bool) × Fin 3)) (w : List (Component N)) :
    pairWeight d v * spinWeight d w * ‖pairedReading cut U v (word w)‖ ≤
      Real.sqrt w.length.factorial * chiralMass cut U (fun i => d i ^ 2) [] := by
  refine pairedReading_abs cut U d hu _ (chiralMass_nonneg cut U _ _ hu
    (fun i => sq_nonneg _)) ?_ v w
  intro u
  have hh := chiralMass_weighted_le cut U hu d [] u
  rw [List.append_nil] at hh
  have h0 : ∀ i : (Lattice N × Bool) × Fin 3, 0 ≤ (0 : (Lattice N × Bool) × Fin 3 → ℝ) i :=
    fun _ => le_rfl
  rw [pairedReading_eq,← chiralPair_zero,← chiralMass_cast cut U _ u hu h0,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (chiralMass_nonneg cut U _ _ hu h0)]
  exact le_trans (mul_le_mul_of_nonneg_left (chiralMass_zero_le cut U hu _
    (fun _ => sq_nonneg _) u) (sq_nonneg _)) hh

theorem pairedReading_mass (hu : Regular U) (d : ℝ) (hd : d^2 < 1)
    (v : List ((Lattice N × Bool) × Fin 3)) (w : List (Component N)) :
    d^(2*v.length+w.length) * ‖pairedReading cut U v (word w)‖ ≤
      Real.sqrt w.length.factorial * (gluinoIntegral cut U (d^2) 0).re := by
  have h := pairedReading_source cut U hu (fun _ => d) v w
  rw [chiralMass_uniform cut U hu _ hd,massPoly_eval] at h
  simpa only [pairWeight,spinWeight,List.map_const',List.prod_replicate,← pow_mul,
    ← pow_add,Nat.mul_comm v.length 2] using h

end
end Paper.Occupied
