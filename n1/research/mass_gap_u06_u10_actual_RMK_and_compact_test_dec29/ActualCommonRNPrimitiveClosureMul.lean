import XuGap.ActualCommonRNPrimitiveActualClosure
import XuGap.ActualCommonRNPrimitiveLinearAlgebra
noncomputable section
open Set Topology
namespace XuGap
/-- Multiplication on the literal original bounded-operator closure
is preserved by the norm-continuous same-fiber extension. -/
theorem actualPrimitiveClosureMul {X Y:Type} [NormedRing X] [NormedRing Y]
    (B:ℕ→X) (hMul:∀ n m,∃ k,B k=B n*B m)
    (R:closure (range B)→Y) (hR:Continuous R)
    (hM:∀ n m k,B k=B n*B m→
      R ⟨B k,subset_closure (mem_range_self k)⟩=
      R ⟨B n,subset_closure (mem_range_self n)⟩*
      R ⟨B m,subset_closure (mem_range_self m)⟩):
    ∃ hClosed:∀ x y:closure (range B), (x:X)*(y:X)∈closure (range B),
      ∀ x y:closure (range B),R ⟨(x:X)*(y:X),hClosed x y⟩=R x*R y:=by
  let C:=closure (range B)
  let X0:=range B
  let e:X0→C:=fun x=>⟨x,subset_closure x.property⟩
  have hD:DenseRange e:=by
    rw [Metric.denseRange_iff]
    intro x ε hε
    obtain ⟨y,hy,hd⟩:=Metric.mem_closure_iff.1 x.property ε hε
    exact ⟨⟨y,hy⟩,hd⟩
  have hClosed:∀ x y:C,(x:X)*(y:X)∈C:=by
    intro x y
    refine hD.induction_on x ?_ ?_
    · exact isClosed_closure.preimage (continuous_subtype_val.mul continuous_const)
    · intro a
      refine hD.induction_on y ?_ ?_
      · exact isClosed_closure.preimage (continuous_const.mul continuous_subtype_val)
      · intro b
        obtain ⟨n,hn⟩:=a.property
        obtain ⟨m,hm⟩:=b.property
        obtain ⟨k,hk⟩:=hMul n m
        exact subset_closure ⟨k,by change B k=(a:X)*(b:X); rw [hk,hn,hm]⟩
  refine ⟨hClosed,?_⟩
  intro x y
  refine hD.induction_on x ?_ ?_
  · apply isClosed_eq
    · exact hR.comp ((continuous_subtype_val.mul continuous_const).subtype_mk _)
    · exact hR.mul continuous_const
  · intro a
    refine hD.induction_on y ?_ ?_
    · apply isClosed_eq
      · exact hR.comp ((continuous_const.mul continuous_subtype_val).subtype_mk _)
      · exact continuous_const.mul hR
    · intro b
      obtain ⟨n,hn⟩:=a.property
      obtain ⟨m,hm⟩:=b.property
      obtain ⟨k,hk⟩:=hMul n m
      have ha:e a=⟨B n,subset_closure (mem_range_self n)⟩:=Subtype.ext hn.symm
      have hb:e b=⟨B m,subset_closure (mem_range_self m)⟩:=Subtype.ext hm.symm
      have hc:(⟨(e a:X)*(e b:X),hClosed (e a) (e b)⟩:C)=⟨B k,subset_closure (mem_range_self k)⟩:=by
        apply Subtype.ext
        change (a:X)*(b:X)=B k
        rw [hk,hn,hm]
      rw [hc,ha,hb]
      exact hM n m k hk
#print axioms XuGap.actualPrimitiveClosureMul
end XuGap
