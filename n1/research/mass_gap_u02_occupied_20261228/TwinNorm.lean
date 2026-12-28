import XuGap.TwinQuadratic
import XuGap.PositivePairs

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# A norm identity including the single-slot terms

Each chirality line gives four choices, with the full chirality pair
in the fourth term. Both orders are retained before taking the norm.
-/

variable {n : ℕ}

def fullSquares (W : Ket (Slot n)) : List (Line n) → Bra (Slot n) → ℝ
  | [], a => Complex.normSq (W a)
  | x::l, a => fullSquares W l a +
      (fullSquares W l (centered charge x.row a) +
       fullSquares W l (centered charge (partner x.row) a)) +
      fullSquares W l (x.put a)

theorem paired_fill (l : List (Line n)) (F : Twins (Slot n)) :
    read ((l.reverse.map (secondOrder ∘ pairedWord)).prod F) = F (fill l) (fill l) := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    rw [List.reverse_cons,List.map_append,List.prod_append,
      List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Module.End.mul_apply,
      ih,Function.comp_apply,paired_second,fill_step]

def acrossFill (l : List (Line n)) : OnTwins (Slot n) :=
  (l.map (fun x => secondOrder (Complex.I • splitWord x))).prod

variable [NeZero n] {U : Config n} {β : ℝ} (e : Even n) (ha : gaugeDensity β U ≠ 0)
include e ha

theorem across_fill (l : List (Line n)) {a b : Bra (Slot n)} (h : Mates a b)
    {d : Bool} (ht : parity a = signOf d • a) :
    acrossFill l (double (original U)) a b =
      phaseOf d * (fullSquares (original U) l a : ℂ) := by
  induction l generalizing a b d with
  | nil =>
    change original U a * original U b = phaseOf d * (Complex.normSq (original U a):ℂ)
    rw [h.evaluate e ha,← Complex.mul_conj,← mul_assoc,← phase_original U ht]
  | cons x l ih =>
    change secondOrder (Complex.I • splitWord x) (acrossFill l (double (original U))) a b = _
    have t := ih (h.other x.row) (next_parity ht _)
    rw [map_neg] at t
    rw [split_second _ _ _ _ ht,ih h ht,ih (h.center _) (next_parity ht _),
      ih (h.pair _) (put_parity _ ht),sub_eq_add_neg,t,← mul_add,← mul_assoc,next_phase,
      fullSquares,Complex.ofReal_add,Complex.ofReal_add,Complex.ofReal_add]
    ring

theorem actual_unit_pairs (l : List (Line n)) :
    (fullSquares (original U) l.reverse 1 : ℂ) = original U (fill l) * original U (fill l) := by
  have t := quadratic_rotation (moment U) pairedWord splitWord (actual_rotation ha) l.reverse
  have q := across_fill e ha l.reverse Mates.unit (d := false) (by rw [parity_empty,signOf,one_smul])
  rw [phaseOf,one_mul] at q
  exact q.symm.trans (t.symm.trans (paired_fill l (double (original U))))

theorem actual_unit_frame :
    fullSquares (original U) (chargeBasis n).reverse 1 = 1 := by
  apply Complex.ofReal_injective
  rw [actual_unit_pairs e ha,normalized_fill U e,one_mul,Complex.ofReal_one]

#print axioms XuGap.OriginalMeasure.Occupied.paired_fill
#print axioms XuGap.OriginalMeasure.Occupied.across_fill
#print axioms XuGap.OriginalMeasure.Occupied.actual_unit_pairs
#print axioms XuGap.OriginalMeasure.Occupied.actual_unit_frame

end XuGap.OriginalMeasure.Occupied
