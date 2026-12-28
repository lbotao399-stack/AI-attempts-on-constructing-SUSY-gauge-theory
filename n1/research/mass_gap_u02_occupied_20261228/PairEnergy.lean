import XuGap.TwinNorm

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The four choices of a line have no multiplicity or phase weight
-/

variable {n : ℕ}

theorem fill_perm {l s : List (Line n)} (h : l.Perm s) : fill l = fill s := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [fill_step,fill_step,ih]
  | swap x y l =>
    simp only [fill_step,map_add]
    rw [x.comm y]
    abel
  | trans _ _ ih jh => exact ih.trans jh

theorem full_invariant (W : Ket (Slot n)) (l : List (Line n)) (a : Bra (Slot n))
    {c : ℂ} (h : conj c * c = 1) :
    fullSquares W l (c • a) = fullSquares W l a := by
  induction l generalizing a with
  | nil =>
    rw [fullSquares,fullSquares,map_smul,smul_eq_mul,map_mul]
    have t : Complex.normSq c = 1 := by
      apply Complex.ofReal_injective
      rw [← Complex.mul_conj,mul_comm,h,Complex.ofReal_one]
    rw [t,one_mul]
  | cons x l ih =>
    simp only [fullSquares,map_smul,ih]

theorem full_phase (W : Ket (Slot n)) (l : List (Line n)) (a : Bra (Slot n)) :
    fullSquares W l ((-Complex.I) • a) = fullSquares W l a := by
  apply full_invariant
  rw [map_neg,Complex.conj_I,neg_neg,mul_neg,Complex.I_mul_I,neg_neg]

theorem full_coordinate (W : Ket (Slot n)) (l : List (Line n)) (a : Bra (Slot n))
    (i j : Slot n) (h : unitRow i ᵥ* charge = unitRow j) :
    fullSquares W (coordinate i::l) a =
      (fullSquares W l a + fullSquares W l (centered charge (unitRow j) a)) +
      (fullSquares W l (centered charge (unitRow i) a) +
       fullSquares W l (centered charge (unitRow j) (centered charge (unitRow i) a))) := by
  have t : fullSquares W l (centered charge (unitRow j) a) =
      fullSquares W l (centered charge (partner (coordinate i).row) a) := by
    rw [← h,coordinate_charge,map_smul,LinearMap.smul_apply,
      full_invariant W l _ (show conj (-(coordinate i).sign) * _ = 1 by
        rw [map_neg,Line.real,neg_mul_neg,Line.square])]
    rfl
  rw [fullSquares,coordinate_put,h,t]
  change _ + (fullSquares W l (centered charge (unitRow i) a) + _) + _ = _
  abel

variable [NeZero n] {U : Config n} {β : ℝ}

theorem unit_frame (e : Even n) (ha : gaugeDensity β U ≠ 0) :
    fullSquares (original U) (chargeBasis n) 1 = 1 := by
  apply Complex.ofReal_injective
  have t := actual_unit_pairs e ha (chargeBasis n).reverse
  rw [List.reverse_reverse,fill_perm (List.reverse_perm _),normalized_fill U e,one_mul] at t
  rw [t,Complex.ofReal_one]

#print axioms XuGap.OriginalMeasure.Occupied.fill_perm
#print axioms XuGap.OriginalMeasure.Occupied.full_invariant
#print axioms XuGap.OriginalMeasure.Occupied.full_phase
#print axioms XuGap.OriginalMeasure.Occupied.full_coordinate
#print axioms XuGap.OriginalMeasure.Occupied.unit_frame

end XuGap.OriginalMeasure.Occupied
