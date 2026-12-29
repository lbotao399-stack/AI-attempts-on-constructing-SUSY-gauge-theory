import XuGap.ActualFarGridSymbol
noncomputable section
open MeasureTheory Filter Topology Finset
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S:JointSpectrum H)

theorem actualFarReadSum_bounded {I:Type*} [DecidableEq I] (s:Finset I) (a:I→FourMomentum→ℂ)
    (h:∀ i∈s,BoundedSymbol (a i)):
    BoundedSymbol (fun p=>∑ j∈s,a j p):=by
  induction s using Finset.induction_on with
  | empty=>exact ⟨measurable_const,0,by simp⟩
  | insert j s hj ih=>
    have ha:=h j (mem_insert_self _ _)
    have hb:=ih (fun i hi=>h i (mem_insert_of_mem hi))
    obtain ⟨hm,C,hC⟩:=ha
    obtain ⟨hm',D,hD⟩:=hb
    rw [show (fun p=>∑ i∈insert j s,a i p)=(fun p=>a j p+∑ i∈s,a i p) by ext p; rw [sum_insert hj]]
    exact ⟨hm.add hm',C+D,fun p=>(norm_add_le _ _).trans (add_le_add (hC p) (hD p))⟩

theorem actualFarReadSum {I:Type*} [DecidableEq I] (s:Finset I) (a:I→FourMomentum→ℂ)
    (h:∀ i∈s,BoundedSymbol (a i)):
    S.read (fun p=>∑ j∈s,a j p)=∑ j∈s,S.read (a j):=by
  induction s using Finset.induction_on with
  | empty=>simpa using S.zero
  | insert j s hj ih=>
    simp only [Finset.sum_insert hj]
    have hg:=actualFarReadSum_bounded s a (fun i hi=>h i (mem_insert_of_mem hi))
    have hsum:BoundedSymbol (fun p=>a j p+∑ i∈s,a i p):=by
      have h':=actualFarReadSum_bounded (insert j s) a h
      simpa only [Finset.sum_insert hj] using h'
    have he:=S.sub hsum hg
    simp only [add_sub_cancel_right] at he
    have h' := sub_eq_iff_eq_add.mp he.symm
    rw [h',ih (fun i hi=>h i (mem_insert_of_mem hi))]

#print axioms XuGap.actualFarReadSum_bounded
#print axioms XuGap.actualFarReadSum
end XuGap
