import XuGap.ActualCommonRNPrimitiveClosureAdd
import XuGap.ActualCommonRNPrimitiveClosureStar
noncomputable section
open Set Topology
namespace XuGap
/-- All complex scalars preserve the literal closure of the rational-complex
operator algebra, and its norm-continuous same-fiber action is complex-linear. -/
theorem actualPrimitiveClosureComplex {X Y:Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℂ X] [NormedSpace ℂ Y]
    (B:ℕ→X) (hSmul:∀ (a:ℚ×ℚ) (n:ℕ),∃ k,B k=actualRatComplex a•B n)
    (R:closure (range B)→Y) (hR:Continuous R)
    (hS:∀ (a:ℚ×ℚ) n k,B k=actualRatComplex a•B n→
      R ⟨B k,subset_closure (mem_range_self k)⟩=actualRatComplex a•R ⟨B n,subset_closure (mem_range_self n)⟩):
    ∃ hClosed:∀ (c:ℂ) (x:closure (range B)),c•(x:X)∈closure (range B),
      ∀ (c:ℂ) (x:closure (range B)),R ⟨c•(x:X),hClosed c x⟩=c•R x:=by
  let C:=closure (range B)
  let X0:=range B
  let e:X0→C:=fun x=>⟨x,subset_closure x.property⟩
  have hD:DenseRange e:=by
    rw [Metric.denseRange_iff]
    intro x ε hε
    obtain ⟨y,hy,hd⟩:=Metric.mem_closure_iff.1 x.property ε hε
    exact ⟨⟨y,hy⟩,hd⟩
  have hClosed:∀ (c:ℂ) (x:C),c•(x:X)∈C:=by
    intro c x
    refine actualRatComplex_dense.induction_on c ?_ ?_
    · exact isClosed_closure.preimage (continuous_id.smul continuous_const)
    · intro a
      refine hD.induction_on x ?_ ?_
      · exact isClosed_closure.preimage (continuous_const.smul continuous_subtype_val)
      · intro b
        obtain ⟨n,hn⟩:=b.property
        obtain ⟨k,hk⟩:=hSmul a n
        exact subset_closure ⟨k,by change B k=actualRatComplex a•(b:X);rw [hk,hn]⟩
  refine ⟨hClosed,?_⟩
  intro c x
  refine actualRatComplex_dense.induction_on c ?_ ?_
  · apply isClosed_eq
    · exact hR.comp ((continuous_id.smul continuous_const).subtype_mk _)
    · exact continuous_id.smul continuous_const
  · intro a
    refine hD.induction_on x ?_ ?_
    · apply isClosed_eq
      · exact hR.comp ((continuous_const.smul continuous_subtype_val).subtype_mk _)
      · exact continuous_const.smul hR
    · intro b
      obtain ⟨n,hn⟩:=b.property
      obtain ⟨k,hk⟩:=hSmul a n
      have hb:e b=⟨B n,subset_closure (mem_range_self n)⟩:=Subtype.ext hn.symm
      have hc:(⟨actualRatComplex a•(e b:X),hClosed _ _⟩:C)=⟨B k,subset_closure (mem_range_self k)⟩:=by
        apply Subtype.ext
        change actualRatComplex a•(b:X)=B k
        rw [hk,hn]
      rw [hc,hb]
      exact hS a n k hk
#print axioms XuGap.actualPrimitiveClosureComplex
end XuGap
