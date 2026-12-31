import PairedWords.RawContact

/-! Move the part annihilated on the left to the front and put the remaining component at the back. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory TwistedVacuum
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)

def wick (F : Fermions (Slot n) A) : List (Slot n) → A
  | [] => 1
  | i::l => surplus F i * wick F l + ((-1:ℂ)^l.length) • (wick F l * col F false i)

def contractions (i : Slot n) (l : List (Slot n)) : A :=
  ∑ j : Fin l.length, ((-1:ℂ) ^ j.val * contact i l[j]) • wick F (l.eraseIdx j)

theorem contractions_cons (a i : Slot n) (l : List (Slot n)) :
    contractions F a (i::l) = contact a i • wick F l -
      surplus F i * contractions F a l + ((-1:ℂ)^l.length) • (contractions F a l * col F false i) := by
  unfold contractions
  change (∑ j : Fin (l.length+1), ((-1:ℂ) ^ j.val * contact a ((i::l)[j.val]'j.isLt)) •
    wick F ((i::l).eraseIdx j)) = _
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,Fin.getElem_fin,List.getElem_cons_zero,List.getElem_cons_succ,
    pow_zero,one_mul,List.eraseIdx_cons_zero,List.eraseIdx_cons_succ,wick,
    Finset.mul_sum,Finset.sum_mul,Finset.smul_sum]
  rw [sub_eq_add_neg,add_assoc,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have q : l.length = (l.eraseIdx j).length + 1 := by
    rw [List.length_eraseIdx_of_lt j.isLt]
    have hj := j.isLt
    omega
  have he : ((-1:ℂ)^l.length) = -((-1:ℂ)^(l.eraseIdx j).length) := by
    exact (congrArg (fun p : ℕ => (-1:ℂ)^p) q).trans (by rw [pow_succ,mul_neg_one])
  simp only [he,pow_succ,smul_add,smul_mul_assoc,mul_smul_comm,smul_smul]
  module

#print axioms PairedWords.wick
#print axioms PairedWords.contractions
#print axioms PairedWords.contractions_cons

end PairedWords
end
