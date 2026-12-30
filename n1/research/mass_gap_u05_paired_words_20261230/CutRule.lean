import PairedWords.Cuts

/-! Keep the leading factor or replace it by minus its one-point function, in both orders. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
open scoped ComplexConjugate

def nilCuts : Cuts [] where
  count := 1
  keep := fun _ => []
  omitList := fun _ => []
  kept := fun _ => .slnil
  dropped := fun _ => .slnil
  expand := by
    intro _ _ _ b X z
    simp [weight,chain]

def consCuts {w : Word} (p : Mark) (C : Cuts w) : Cuts (p :: w) where
  count := C.count + C.count
  keep := Fin.append (fun j => p :: C.keep j) C.keep
  omitList := Fin.append C.omitList (fun j => p :: C.omitList j)
  kept := by
    intro j
    refine Fin.addCases (fun x => ?_) (fun x => ?_) j
    · simpa only [Fin.append_left,Fin.append_right] using (C.kept x).cons₂ p
    · simpa only [Fin.append_left,Fin.append_right] using (C.kept x).cons p
  dropped := by
    intro j
    refine Fin.addCases (fun x => ?_) (fun x => ?_) j
    · simpa only [Fin.append_left,Fin.append_right] using (C.dropped x).cons p
    · simpa only [Fin.append_left,Fin.append_right] using (C.dropped x).cons₂ p
  expand := by
    intro A _ _ b X z
    rw [Fin.sum_univ_add]
    cases b
    · simp only [Fin.append_left,Fin.append_right,weight_cons,forward_cons,C.expand]
      rw [subtract,sub_mul,smul_mul_assoc,one_mul]
      simp only [Finset.mul_sum,Finset.smul_sum,mul_smul_comm,
        smul_smul,neg_mul,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]
    · simp only [Fin.append_left,Fin.append_right,weight_cons,backward_cons,C.expand]
      rw [subtract,mul_sub,mul_smul_comm,mul_one]
      simp only [Finset.sum_mul,Finset.smul_sum,smul_mul_assoc,
        smul_smul,neg_mul,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]

def cuts : ∀ w : Word, Cuts w
  | [] => nilCuts
  | p::w => consCuts p (cuts w)

#print axioms PairedWords.nilCuts
#print axioms PairedWords.consCuts
#print axioms PairedWords.cuts

end PairedWords
end
