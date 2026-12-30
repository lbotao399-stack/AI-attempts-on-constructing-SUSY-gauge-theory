import PairedWords.Slots

/-! Resolve the ordered field into the actual finite profile coordinates and its subtraction. -/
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
variable (D : Notes tr) (i N : ℕ) (V : Fin k → Label)

def atMark (V : Label) (f : Test) (U : Config (tr.size i N)) : Obs (tr.size i N) :=
  order (D.R.smear i N V f U) - algebraMap ℂ (Obs ((massless tr).size i N)) (D.z i N V f)

theorem resolve_smear (j : Fin k) (f : Test) (U : Config (tr.size i N)) :
    order (D.R.smear i N (V j) f U) =
    ∑ q : Slots D.R i N V, LatticeDag.ChargeWitness.read D.R i N V f q •
      parts D i N V j (some q) U := by
  classical
  let T := Finset.univ.biUnion fun j => (D.R.ren i N (V j)).support
  rw [Fintype.sum_prod_type]
  simp only [Renormalization.smear,map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum_of_support_subset (s := T) _
    (Finset.subset_biUnion_of_mem (fun j => (D.R.ren i N (V j)).support) (Finset.mem_univ j)) _
    (fun γ _ => by simp),Finset.smul_sum,map_sum,← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [LatticeDag.ChargeWitness.read,parts,map_smul,smul_smul]
  rw [mul_comm]
  rfl

theorem field_formula (j : Fin k) (f : Test) :
    atMark D i N (V j) f =
      ∑ q, points D i N V j f q • parts D i N V j q := by
  funext U
  rw [Fintype.sum_option,Pi.add_apply,Finset.sum_apply,atMark,resolve_smear D i N V j f]
  simp only [points,parts,Pi.smul_apply,neg_smul,Algebra.smul_def,mul_one,sub_eq_add_neg]
  rw [add_comm,map_neg]
  rfl

#print axioms PairedWords.atMark
#print axioms PairedWords.resolve_smear
#print axioms PairedWords.field_formula

end PairedWords
end
