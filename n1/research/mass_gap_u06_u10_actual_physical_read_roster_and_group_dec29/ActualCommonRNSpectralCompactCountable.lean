import XuGap.ActualCommonRNSpectralPhysicalApprox
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped CompactlySupported
namespace XuGap
/-- A countable compact-real roster uniformly approximates every literal
compact profile. Restrict support to a fixed closed ball, take a dense
sequence in the actual image of restrictions, and choose original
compact profile preimages. Outside the ball both functions vanish. -/
theorem actualCompactRealCountable :
    ∃ c:ℕ→ℕ→(C_c(FourMomentum,ℝ)),∀ f:C_c(FourMomentum,ℝ),∀ ε:ℝ,0<ε→
      ∃ n k,∀ p,‖f p-c n k p‖<ε:=by
  have hs (n:ℕ):
      ∃ c:ℕ→(C_c(FourMomentum,ℝ)),∀ f:C_c(FourMomentum,ℝ),
        tsupport f⊆Metric.closedBall (0:FourMomentum) (n:ℝ)→∀ ε:ℝ,0<ε→∃ k,∀ p,‖f p-c k p‖<ε:=by
    let K:=Metric.closedBall (0:FourMomentum) (n:ℝ)
    let X:Type:=K
    letI:CompactSpace X:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let D:Type:={f:C_c(FourMomentum,ℝ)//tsupport f⊆K}
    let r:D→C(X,ℝ):=fun f=>⟨fun x=>f.1 x.1,f.1.continuous.comp continuous_subtype_val⟩
    let Y:Type:=range r
    letI:Nonempty Y:=⟨⟨r ⟨0,by change tsupport (fun _:FourMomentum=>(0:ℝ))⊆K; simp [tsupport,Function.support] ⟩,mem_range_self _⟩⟩
    letI:SeparableSpace Y:=inferInstance
    obtain ⟨d,hd⟩:=TopologicalSpace.exists_dense_seq Y
    let a:ℕ→D:=fun k=>Classical.choose (d k).property
    have ha(k:ℕ):r (a k)=(d k).1:=Classical.choose_spec (d k).property
    refine ⟨fun k=>(a k).1,?_⟩
    intro f hf ε hε
    let z:Y:=⟨r ⟨f,hf⟩,mem_range_self _⟩
    obtain ⟨k,hk⟩:=Metric.denseRange_iff.1 hd z ε hε
    have hh:dist (r ⟨f,hf⟩) (r (a k))<ε:=by
      rw [ha]
      exact hk
    refine ⟨k,fun p=>?_⟩
    by_cases hp:p∈K
    · have hPoint:=ContinuousMap.dist_apply_le_dist (f:=r ⟨f,hf⟩) (g:=r (a k)) (⟨p,hp⟩:X)
      exact hPoint.trans_lt hh
    · have h0:f p=0:=image_eq_zero_of_nmem_tsupport (fun ht=>hp (hf ht))
      have h1:(a k).1 p=0:=image_eq_zero_of_nmem_tsupport (fun ht=>hp ((a k).property ht))
      rw [h0,h1,sub_self,norm_zero]
      exact hε
  choose c hc using hs
  refine ⟨c,?_⟩
  intro f ε hε
  obtain ⟨r,hr⟩:=f.hasCompactSupport.isBounded.subset_closedBall (0:FourMomentum)
  obtain ⟨n,hn⟩:=exists_nat_ge r
  obtain ⟨k,hk⟩:=hc n f (hr.trans (Metric.closedBall_subset_closedBall hn)) ε hε
  exact ⟨n,k,hk⟩
#print axioms XuGap.actualCompactRealCountable
end XuGap
