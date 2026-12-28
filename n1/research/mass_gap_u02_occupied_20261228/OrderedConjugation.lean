import XuGap.PhysicalCongruence
import XuGap.ChiralPartners

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Complex conjugation on the complete ordered polynomial
-/

variable {N k : ℕ}

theorem conjugate_ordered (A : Kernel N) (f : Rows N k) :
    conj (orderedWord N k A f) =
      orderedWord N k (A.map conj) (fun i j => conj (f i j)) := by
  unfold orderedWord
  split
  · split <;> simp
  split
  · simp only [map_div₀,map_mul,map_sum,map_prod,map_intCast,map_pow,map_ofNat,
      map_natCast,Matrix.map_apply]
  simp

variable {n : ℕ}

theorem conjugate_source (M : Op n) (f : Fin k → Test (Slot n)) :
    conj (orderedWord (slotCount n) k (orderedMatrix M) (orderRows f)) =
      orderedWord (slotCount n) k (orderedMatrix (M.map conj))
        (orderRows (fun i j => conj (f i j))) :=
  conjugate_ordered _ _

theorem paired_congruence {M : Op n} (h : (slotSwap n).fixed M) :
    (liftSpin spinJ)ᵀ * (M.map conj) * liftSpin spinJ = M := by
  let J := slotSwap n
  ext i j
  have e : (liftSpin (n := n) spinJ)ᵀ = -liftSpin spinJ := by
    have s := skewJ_transpose (n := n)
    rwa [Matrix.transpose_neg,neg_eq_iff_eq_neg] at s
  rw [mul_assoc,e,neg_mul,Matrix.neg_apply,left_J,Matrix.mul_apply]
  simp only [slot_entry,Matrix.map_apply]
  rw [sum_eq_single_of_mem (J.flip j) (mem_univ _)]
  · rw [J.twice,if_pos rfl,h,J.twice,J.twice,J.opposite,J.opposite]
    calc
      _ = J.coeff i * J.coeff i * (J.coeff j * J.coeff j) * M i j := by ring
      _ = _ := by rw [J.square,J.square,one_mul,one_mul]
  · intro a _ ha
    rw [if_neg (show J.flip a ≠ j from fun eq => ha (by rw [← eq,J.twice])),mul_zero]

theorem ordered_map (M : Op n) :
    orderedMatrix (M.map conj) = (orderedMatrix M).map conj := rfl

theorem remains_skew {M : Op n} (s : Skew (orderedMatrix M)) :
    Skew (orderedMatrix (M.map conj)) := by
  intro i j
  rw [ordered_map,Matrix.map_apply,s,Matrix.map_apply,map_neg]

#print axioms XuGap.OriginalMeasure.Occupied.conjugate_ordered
#print axioms XuGap.OriginalMeasure.Occupied.conjugate_source
#print axioms XuGap.OriginalMeasure.Occupied.paired_congruence
#print axioms XuGap.OriginalMeasure.Occupied.ordered_map
#print axioms XuGap.OriginalMeasure.Occupied.remains_skew

end XuGap.OriginalMeasure.Occupied
