import XuGap.ActualCommonRNPrimitiveActualClosureMul
import XuGap.ActualCommonRNPrimitiveStarAlgebra
noncomputable section
open Set Topology
namespace XuGap
/-- The actual adjoint operation on the original operator closure is
carried to the true adjoint on the completed same RN Hilbert space. -/
theorem actualPrimitiveClosureStar {X Y:Type} [NormedRing X] [NormedRing Y]
    [Star X] [Star Y] [ContinuousStar X] [ContinuousStar Y]
    (B:ℕ→X) (hStar:∀ n,∃ k,B k=star (B n))
    (R:closure (range B)→Y) (hR:Continuous R)
    (hS:∀ n k,B k=star (B n)→
      R ⟨B k,subset_closure (mem_range_self k)⟩=star (R ⟨B n,subset_closure (mem_range_self n)⟩)):
    ∃ hClosed:∀ x:closure (range B),star (x:X)∈closure (range B),
      ∀ x:closure (range B),R ⟨star (x:X),hClosed x⟩=star (R x):=by
  let C:=closure (range B)
  let X0:=range B
  let e:X0→C:=fun x=>⟨x,subset_closure x.property⟩
  have hD:DenseRange e:=by
    rw [Metric.denseRange_iff]
    intro x ε hε
    obtain ⟨y,hy,hd⟩:=Metric.mem_closure_iff.1 x.property ε hε
    exact ⟨⟨y,hy⟩,hd⟩
  have hClosed:∀ x:C,star (x:X)∈C:=by
    intro x
    refine hD.induction_on x ?_ ?_
    · exact isClosed_closure.preimage (continuous_star.comp continuous_subtype_val)
    · intro a
      obtain ⟨n,hn⟩:=a.property
      obtain ⟨k,hk⟩:=hStar n
      exact subset_closure ⟨k,by change B k=star (a:X);rw [hk,hn]⟩
  refine ⟨hClosed,?_⟩
  intro x
  refine hD.induction_on x ?_ ?_
  · apply isClosed_eq
    · exact hR.comp ((continuous_star.comp continuous_subtype_val).subtype_mk _)
    · exact continuous_star.comp hR
  · intro a
    obtain ⟨n,hn⟩:=a.property
    obtain ⟨k,hk⟩:=hStar n
    have ha:e a=⟨B n,subset_closure (mem_range_self n)⟩:=Subtype.ext hn.symm
    have hc:(⟨star (e a:X),hClosed (e a)⟩:C)=⟨B k,subset_closure (mem_range_self k)⟩:=by
      apply Subtype.ext
      change star (a:X)=B k
      rw [hk,hn]
    rw [hc,ha]
    exact hS n k hk
#print axioms XuGap.actualPrimitiveClosureStar
end XuGap
