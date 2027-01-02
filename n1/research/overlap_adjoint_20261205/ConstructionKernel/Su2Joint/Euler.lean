import Su2Joint.Logarithm

/-! Descending Berezin recursion divides only by the number of unoccupied slots. It works for arbitrary matrices, including the zero matrix. -/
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

open CliffordAlgebra

theorem count_variation {k : ℕ} (f : Fin k → Test (Slot n)) :
    Block.variation (1:Op n) (blade f) = (k:ℂ) • blade f := by
  induction k with
  | zero => rw [blade_nil,variation_one,Nat.cast_zero,zero_smul]
  | succ k ih =>
    rw [blade_head,variation_product,variation_letter,Matrix.vecMul_one,ih,mul_smul_comm,
      Nat.cast_succ,add_smul,one_smul,add_comm]

theorem count_free {k : ℕ} (f : Fin k → Test (Slot n)) :
    ∑ i : Slot n, contractLeft (coordinate i) (gen (Pi.single i 1) * blade f) =
      ((slotCount n:ℂ) - (k:ℂ)) • blade f := by
  have he (j : Slot n) : (1 : Op n) j = Pi.single j 1 := by
    funext r
    exact Matrix.one_eq_pi_single
  have hv := count_variation f
  simp only [Block.variation,he] at hv
  simp only [coordinate_step,Pi.single_eq_same,one_smul,Finset.sum_sub_distrib,hv,
    Finset.sum_const,Finset.card_univ,Fintype.card_congr (slotOrder n),Fintype.card_fin,
    sub_smul,Nat.cast_smul_eq_nsmul]

def equation (A : Op n) (F : Ket (Slot n)) :=
  ∀ i : Slot n, ∀ p : Bra (Slot n),
    F (gen (A i) * p) = - F (contractLeft (coordinate i) p)

theorem raise_two (A : Op n) (F : Ket (Slot n)) (h : equation A F)
    {k : ℕ} (f : Fin k → Test (Slot n)) :
    ((slotCount n:ℂ) - (k:ℂ)) * F (blade f) =
      ∑ i : Slot n, - F (blade (Fin.cons (A i) (Fin.cons (Pi.single i 1) f))) := by
  rw [← smul_eq_mul,← map_smul,← count_free,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [blade_head,Fin.cons_zero,Fin.cons_succ,h i,neg_neg]

theorem unique (A : Op n) (F G : Ket (Slot n)) (h : equation A F) (g : equation A G)
    (top : ∀ f : Fin (slotCount n) → Test (Slot n), F (blade f) = G (blade f)) : F = G := by
  apply blade_ext
  suffices ∀ d k : ℕ, slotCount n - k = d → ∀ f : Fin k → Test (Slot n),
      F (blade f) = G (blade f) from fun k f => this _ k rfl f
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro k hd f
    rcases lt_trichotomy k (slotCount n) with hk|hk|hk
    · have hne : (slotCount n:ℂ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk.ne')
      apply mul_left_cancel₀ hne
      rw [raise_two A F h,raise_two A G g]
      exact Finset.sum_congr rfl (fun i _ => congrArg Neg.neg (ih (slotCount n - (k+2))
        (by omega) (k+2) rfl _))
    · subst k
      exact top f
    · rw [high_blade (by rwa [Fintype.card_congr (slotOrder n),Fintype.card_fin]) f,map_zero,map_zero]

end XuGap.Su2Construction.Joint
end
