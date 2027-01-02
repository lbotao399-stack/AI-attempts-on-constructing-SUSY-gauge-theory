import Su2Joint.SourceOrder

/-! All-degree bound for the complete source exponential. Each independently weighted row appears once in the exponent. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {J : Type} [DecidableEq J] [Fintype J] (ρ : Weights J) (f : J → Test (Slot n))

theorem insertion_factor_bound (j : J) :
    exterior (rowSize (Slot n) ρ (h:=2) (by norm_num)) (insertionFactor f j) ≤
      Real.exp (2 * (ρ.value j * len (f j))) := by
  let s := rowSize (Slot n) ρ (h:=2) (by norm_num)
  have he := (exterior_mul s (gen (tagRows (Slot n) J (Pi.single j 1)))
    (gen (physicalRows _ _ (f j)))).trans (mul_le_mul (exterior_gen _ _)
    (exterior_gen _ _) (nonnegative _ _) (s.nonneg _))
  dsimp only [s] at he
  rw [tag_free,tag_unit] at he
  apply (exterior_add _ _ _).trans
  apply (add_le_add (exterior_one _) he).trans
  exact (show 1 + ρ.value j * (2 * len (f j)) = 2 * (ρ.value j * len (f j)) + 1 by ring).le.trans
    (Real.add_one_le_exp _)

theorem generated_cost (L : List J) :
    exterior (rowSize (Slot n) ρ (h:=2) (by norm_num)) (generate f L) ≤
      Real.exp (2 * (L.map fun j => ρ.value j * len (f j)).sum) := by
  induction L with
  | nil => rw [List.map_nil,List.sum_nil,mul_zero,Real.exp_zero]; exact exterior_one _
  | cons j L ih =>
    rw [generate_cons,List.map_cons,List.sum_cons,mul_add,Real.exp_add]
    exact (exterior_mul _ _ _).trans (mul_le_mul (insertion_factor_bound ρ f j) ih
      (nonnegative _ _) (Real.exp_pos _).le)

theorem supplied_cost (p : Bra (Slot n)) :
    exterior (rowSize (Slot n) ρ (h:=2) (by norm_num)) (supplied f Finset.univ.toList p) ≤
      Real.exp (2 * ∑ j, ρ.value j * len (f j)) *
        exterior (spinSize (Slot n) (h:=2) (by norm_num)) p := by
  have h := generated_cost ρ f Finset.univ.toList
  rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset] at h
  exact (exterior_mul _ _ _).trans (mul_le_mul h (tag_embedding ρ p).le
    (nonnegative _ _) (Real.exp_pos _).le)

end XuGap.Su2Construction.Joint
end
