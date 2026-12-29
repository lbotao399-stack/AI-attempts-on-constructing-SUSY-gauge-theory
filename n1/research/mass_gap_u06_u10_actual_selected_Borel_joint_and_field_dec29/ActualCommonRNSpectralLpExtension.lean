import XuGap.ActualCommonRNSpectralCompactLp
noncomputable section
open Set Metric Filter Topology
namespace XuGap
/-- The exact compact L² quotient map has a unique isometric extension
to the full scalar L² space. Multiple compact representatives of one
L² class give the same physical output by the exact distance identity. -/
theorem actualDenseIsometricExtension {D X Y:Type} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    (J:D→X) (hD:DenseRange J) (A:D→Y)
    (hDist:∀ a b,dist (A a) (A b)=dist (J a) (J b)):
    ∃ L:X→Y,Isometry L∧∀ d,L (J d)=A d:=by
  let X0:=range J
  let e:X0→X:=Subtype.val
  let g:X0→Y:=fun x=>A (Classical.choose x.property)
  have hg (d:D):g ⟨J d,mem_range_self d⟩=A d:=by
    apply dist_eq_zero.mp
    have hh:=hDist (Classical.choose (show J d∈range J from mem_range_self d)) d
    have he:=Classical.choose_spec (show J d∈range J from mem_range_self d)
    change J (Classical.choose (show J d∈range J from mem_range_self d))=J d at he
    rw [he,dist_self] at hh
    exact hh
  have hG:∀ x y:X0,dist (g x) (g y)=dist x y:=by
    intro x y
    have hh:=hDist (Classical.choose x.property) (Classical.choose y.property)
    rwa [Classical.choose_spec x.property,Classical.choose_spec y.property] at hh
  have hi:Isometry g:=Isometry.of_dist_eq hG
  have he:Isometry e:=by intro x y;rfl
  have hd:DenseRange e:=by
    rw [Metric.denseRange_iff] at hD ⊢
    intro x ε hε
    obtain ⟨d,hd⟩:=hD x ε hε
    exact ⟨⟨J d,mem_range_self d⟩,hd⟩
  let hI:=he.isUniformInducing.isDenseInducing hd
  let L:=hI.extend g
  have hu:UniformContinuous L:=uniformContinuous_uniformly_extend he.isUniformInducing hd hi.uniformContinuous
  have hL:∀ x:X0,L (e x)=g x:=fun x=>uniformly_extend_of_ind he.isUniformInducing hd hi.uniformContinuous x
  refine ⟨L,Isometry.of_dist_eq ?_,fun d=>(hL ⟨J d,mem_range_self d⟩).trans (hg d)⟩
  intro x y
  refine hd.induction_on x ?_ ?_
  · exact isClosed_eq (hu.continuous.dist continuous_const) (continuous_id.dist continuous_const)
  · intro a
    refine hd.induction_on y ?_ ?_
    · exact isClosed_eq (continuous_const.dist hu.continuous) (continuous_const.dist continuous_id)
    · intro b
      rw [hL,hL,he.dist_eq]
      exact hG a b
#print axioms XuGap.actualDenseIsometricExtension
end XuGap
