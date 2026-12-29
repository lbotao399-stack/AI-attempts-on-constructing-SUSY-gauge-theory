import XuGap.ActualCommonRNPrimitiveNormDistance
noncomputable section
open Set Metric Filter Topology
namespace XuGap
/-- Exact norm completion of a contraction on literal operator values.
The closure is in the ORIGINAL bounded operator space, not a fitted
independent abstract observable algebra. -/
theorem actualPrimitiveClosureExtend {X Y:Type} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    (B:ℕ→X) (T:ℕ→Y) (hDist:∀ n m,dist (T n) (T m)≤dist (B n) (B m)):
    ∃ f:closure (range B)→Y,UniformContinuous f∧
      (∀ n,f ⟨B n,subset_closure (mem_range_self n)⟩=T n)∧
      (∀ x y,dist (f x) (f y)≤dist x y):=by
  let X0:=range B
  let C:=closure (range B)
  let e:X0→C:=fun x=>⟨x,subset_closure x.property⟩
  let g:X0→Y:=fun x=>T (Classical.choose x.property)
  have hg (n:ℕ):g ⟨B n,mem_range_self n⟩=T n:=by
    apply dist_eq_zero.mp
    have hh:=hDist (Classical.choose (show B n∈range B from mem_range_self n)) n
    have hEq:=Classical.choose_spec (show B n∈range B from mem_range_self n)
    change B (Classical.choose (show B n∈range B from mem_range_self n))=B n at hEq
    rw [hEq,dist_self] at hh
    exact le_antisymm hh dist_nonneg
  have hG:∀ x y:X0,dist (g x) (g y)≤dist x y:=by
    intro x y
    have hh:=hDist (Classical.choose x.property) (Classical.choose y.property)
    rw [Classical.choose_spec x.property,Classical.choose_spec y.property] at hh
    exact hh
  have hLip:LipschitzWith 1 g:=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa using hG x y
  have he:Isometry e:=by
    intro x y
    rfl
  have hD:DenseRange e:=by
    rw [Metric.denseRange_iff]
    intro x ε hε
    obtain ⟨y,hy,hd⟩:=Metric.mem_closure_iff.1 x.property ε hε
    exact ⟨⟨y,hy⟩,hd⟩
  let hI:=he.isUniformInducing.isDenseInducing hD
  let f:=hI.extend g
  have hu:UniformContinuous f:=uniformContinuous_uniformly_extend he.isUniformInducing hD hLip.uniformContinuous
  have hf:∀ x:X0,f (e x)=g x:=fun x=>uniformly_extend_of_ind he.isUniformInducing hD hLip.uniformContinuous x
  refine ⟨f,hu,fun n=> (hf ⟨B n,mem_range_self n⟩).trans (hg n),?_⟩
  intro x y
  refine hD.induction_on x ?_ ?_
  · exact isClosed_le (hu.continuous.dist continuous_const) (continuous_id.dist continuous_const)
  · intro a
    refine hD.induction_on y ?_ ?_
    · exact isClosed_le (continuous_const.dist hu.continuous) (continuous_const.dist continuous_id)
    · intro b
      rw [hf,hf,he.dist_eq]
      exact hG a b

#print axioms XuGap.actualPrimitiveClosureExtend
end XuGap
