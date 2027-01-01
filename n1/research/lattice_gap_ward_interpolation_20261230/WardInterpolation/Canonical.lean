import WardInterpolation.TwoColumns
import ActualOriginalSTCurrentCanonicalVector

/-!
# The canonical physical S and T coefficient rows

Evaluate the shifted LatticeSymm columns on each smooth blade and
spin probe. This comparison is at the input to the chronological
inverse. It does not identify a transported or normalized field.
-/

noncomputable section
open LatticeGap LatticeGap.FilledWeightSevenHalves WardWeights
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped Matrix
set_option maxHeartbeats 1100000

namespace WardInterpolation.Native

theorem pair_trace (a b j : Fin 4) :
    (LatticeSymm.pair a b j).val =
      classicalZero.mkQ (traced (.curv [] a b) (.gluino [] j)) := by
  change classicalZero.mkQ (LatticeSymm.rawPair a b j) = _
  simp [LatticeSymm.rawPair, traced, word]

theorem pair_label (p : Plane) (j : Fin 4) :
    LatticeSymm.pair p.val.1 p.val.2 j = currentLabel (p, j) := by
  apply Subtype.ext
  exact pair_trace _ _ _

theorem pair_reverse (a b j : Fin 4) :
    LatticeSymm.pair a b j = -LatticeSymm.pair b a j := by
  apply Subtype.ext
  change (LatticeSymm.pair a b j).val = -(LatticeSymm.pair b a j).val
  rw [pair_trace, pair_trace, flip_curvature a b j]

/-- Evaluation on the two possible orientations of a plane. In particular
there is no spin sum or colour multiplicity left over. -/
theorem read_pair (q : CurrentIndex) (a b j : Fin 4) :
    read q (LatticeSymm.pair a b j) = if j = q.2 then
      (if a = q.1.val.1 ∧ b = q.1.val.2 then (1 : ℂ) else 0) -
      (if a = q.1.val.2 ∧ b = q.1.val.1 then 1 else 0) else 0 := by
  rcases q with ⟨⟨⟨r, s⟩, hrs⟩, k⟩
  change r < s at hrs
  let q : CurrentIndex := (⟨(r, s), hrs⟩, k)
  have pos (x y : Fin 4) (h : x < y) :
      read q (LatticeSymm.pair x y j) = if x = r ∧ y = s ∧ j = k then 1 else 0 := by
    have e := read_new q (⟨(x, y), h⟩, j)
    rw [← pair_label] at e
    simpa [q, and_assoc] using e
  change read q (LatticeSymm.pair a b j) = if j = k then
    (if a = r ∧ b = s then (1 : ℂ) else 0) - (if a = s ∧ b = r then 1 else 0) else 0
  rcases lt_trichotomy a b with hab | rfl | hba
  · have no : ¬(a = s ∧ b = r) := by
      rintro ⟨rfl, rfl⟩
      exact lt_asymm hab hrs
    rw [pos a b hab, if_neg no]
    by_cases hj : j = k <;> simp [hj]
  · have he := congrArg (read q) (pair_reverse a a j)
    rw [map_neg, eq_neg_iff_add_eq_zero, ← two_mul] at he
    have hz := (mul_eq_zero.mp he).resolve_left (by norm_num)
    simp [hz, and_comm]
  · have no : ¬(a = r ∧ b = s) := by
      rintro ⟨rfl, rfl⟩
      exact lt_asymm hba hrs
    rw [pair_reverse a b j, map_neg, pos b a hba, if_neg no]
    by_cases hj : j = k <;> simp [hj, and_comm]

theorem read_act_pair (q : CurrentIndex) (a b i : Fin 4)
    (M : Matrix (Fin 4) (Fin 4) ℂ) :
    read q (LatticeSymm.act M (LatticeSymm.pair a b) i) =
      (if a = q.1.val.1 ∧ b = q.1.val.2 then M i q.2 else 0) -
      (if a = q.1.val.2 ∧ b = q.1.val.1 then M i q.2 else 0) := by
  rw [LatticeSymm.act, map_sum, Finset.sum_eq_single q.2]
  · rw [map_smul, read_pair, if_pos rfl, smul_eq_mul, mul_sub]
    simp only [mul_ite, mul_one, mul_zero]
  · intro j _ hj
    rw [map_smul, read_pair, if_neg hj, smul_zero]
  · simp

theorem plane_row (f : Fin 4 → ℂ) (a r s : Fin 4) :
    (∑ b, if a = r ∧ b = s then f b else 0) = if a = r then f s else 0 := by
  by_cases ha : a = r <;> simp [ha]

/-- The half-sum over ordered planes gives the commutator divided
by two, with the vector gamma on the right. -/
theorem read_S (q : CurrentIndex) (ν i : Fin 4) :
    read q (LatticeSymm.currentS ν i) = originalSVector ν i q := by
  simp only [LatticeSymm.currentS, map_smul, smul_eq_mul, map_sum,
    LatticeSymm.plane, ← LatticeSymm.act_mul, read_act_pair,
    Finset.sum_sub_distrib, plane_row, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [originalSVector, gammaBivector, smul_mul_assoc, sub_mul, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul]

theorem read_T (q : CurrentIndex) (ν i : Fin 4) :
    read q (LatticeSymm.currentT ν i) = originalTVector ν i q := by
  simp only [LatticeSymm.currentT, map_sum, read_act_pair, Finset.sum_sub_distrib,
    plane_row, originalTVector]
  have hn : q.1.val.1 ≠ q.1.val.2 := ne_of_lt q.1.property
  by_cases h : ν = q.1.val.1
  · subst ν
    simp [hn]
  · rw [if_neg h, if_neg h]
    split <;> simp

/-- The reading uses the undotted component and the lattice direction
of the actual list, before any running inverse is applied. -/
theorem read_ST (q : CurrentIndex) (u : Fin 2 → ℂ) (μ : Fin 4) (α : Fin 2) :
    read q (LatticeSymm.current (u 0) (u 1) μ α) =
      originalSTReading u (μ - 1) (LatticeSymm.upper α) q := by
  simp only [LatticeSymm.current, map_add, map_smul, smul_eq_mul, read_S, read_T,
    originalSTReading]

def fromReading (u : Fin 2 → ℂ) : Currents :=
  fun μ α => mix (originalSTReading u (μ - 1) (LatticeSymm.upper α))

theorem fromReading_eq (u : Fin 2 → ℂ) :
    fromReading u = LatticeSymm.current (u 0) (u 1) := by
  funext μ α
  rw [fromReading, ← current_recovered (u 0) (u 1) μ α]
  exact congrArg mix (funext fun q => (read_ST q u μ α).symm)

open GoT LatticeGap.Xi LatticeDag LatticeDag.FieldNodes

/-- Test the two literal input rows against the ordered AP words. -/
theorem original_columns_iff {P : Programme} (R' : Renormalization P.tr)
    (G : ℕ → Set Label) (span : ∀ k, Submodule.span ℂ (G k) = Label.dim k) (n : Names) :
    (TwoBlocks R' G (fromReading ![1, 0]) (fromReading ![0, 1]) ∨
     TwoBlocks R' G (fromReading ![0, 1]) (fromReading ![1, 0])) ↔
      ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ Realizes R' (LatticeSymm.names s t n) := by
  rw [fromReading_eq, fromReading_eq]
  exact two_columns_iff R' G span n

end WardInterpolation.Native
end
