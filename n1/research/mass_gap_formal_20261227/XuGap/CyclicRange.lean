import XuGap.CyclicGraph
import Mathlib.Analysis.InnerProductSpace.Projection

/-!
# Closed cyclic ranges of the joint Borel calculus
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : JointSpectrum H) (y : H)

theorem JointSpectrum.cyclic_closure_norm {z}
    (h : z ∈ (J.cyclicGraph y).topologicalClosure) :
    ‖z.1‖ = ‖z.2‖ := by
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp
    (show z ∈ closure (J.cyclicGraph y : Set _) from h)
  exact tendsto_nhds_unique (((continuous_fst.tendsto z).comp ht).norm.congr
    (fun i => J.cyclic_graph_norm y (ha i))) (((continuous_snd.tendsto z).comp ht).norm)

def JointSpectrum.cyclicLeft :
    (J.cyclicGraph y).topologicalClosure →ₗᵢ[ℂ] H where
  toLinearMap := (LinearMap.fst ℂ _ _).comp (J.cyclicGraph y).topologicalClosure.subtype
  norm_map' z := by
    change ‖z.val.1‖ = ‖z.val‖
    rw [Prod.norm_def,J.cyclic_closure_norm y z.2,max_self]

def JointSpectrum.cyclic := LinearMap.range (J.cyclicLeft y).toLinearMap

theorem JointSpectrum.cyclic_closed [CompleteSpace H] :
    IsClosed (J.cyclic y : Set H) := by
  letI := (J.cyclicGraph y).isClosed_topologicalClosure.completeSpace_coe
  exact (J.cyclicLeft y).isometry.isClosedEmbedding.isClosed_range

theorem JointSpectrum.cyclic_read {f : FourMomentum → ℂ} (h : BoundedSymbol f) :
    J.read f y ∈ J.cyclic y := by
  letI := J.vector_finite y
  obtain ⟨C,hC⟩ := h.2
  have hm : MemLp (f ∘ splitPosition) 2 (J.vectorMeasure y) :=
    MemLp.of_bound (h.1.comp splitPosition_continuous.measurable).aestronglyMeasurable C
      (Eventually.of_forall fun _ => hC _)
  exact ⟨⟨(J.read f y,hm.toLp _),(J.cyclicGraph y).le_topologicalClosure
    ⟨f,h,rfl,hm.coeFn_toLp⟩⟩,rfl⟩

theorem JointSpectrum.cyclic_self : y ∈ J.cyclic y := by
  have h : BoundedSymbol (fun _ => 1) := ⟨measurable_const,1,by simp⟩
  simpa only [J.one,ContinuousLinearMap.one_apply] using J.cyclic_read y h

theorem JointSpectrum.cyclic_approx {x : H} (h : x ∈ J.cyclic y) :
    ∃ f : ℕ → FourMomentum → ℂ, (∀ i, BoundedSymbol (f i)) ∧
      Tendsto (fun i => J.read (f i) y) atTop (𝓝 x) := by
  obtain ⟨z,rfl⟩ := h
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp
    (show z.val ∈ closure (J.cyclicGraph y : Set _) from z.2)
  choose f hf he hu using (fun n => show ∃ f, BoundedSymbol f ∧ J.read f y = (a n).1 ∧
    ((a n).2 : Momentum → ℂ) =ᵐ[J.vectorMeasure y] f ∘ splitPosition from ha n)
  exact ⟨f,hf,((continuous_fst.tendsto z.val).comp ht).congr (fun i => (he i).symm)⟩

theorem JointSpectrum.cyclic_invariant [CompleteSpace H] {x : H}
    (hx : x ∈ J.cyclic y) {f} (h : BoundedSymbol f) :
    J.read f x ∈ J.cyclic y := by
  obtain ⟨g,hg,ht⟩ := J.cyclic_approx y hx
  apply (J.cyclic_closed y).mem_of_tendsto (((J.read f).continuous.tendsto _).comp ht)
  exact Eventually.of_forall (fun n => by
    change J.read f (J.read (g n) y) ∈ _
    rw [← ContinuousLinearMap.mul_apply,← J.mul h (hg n)]
    exact J.cyclic_read y (h.product (hg n)))

#print axioms XuGap.JointSpectrum.cyclic_closure_norm
#print axioms XuGap.JointSpectrum.cyclic_closed
#print axioms XuGap.JointSpectrum.cyclic_read
#print axioms XuGap.JointSpectrum.cyclic_self
#print axioms XuGap.JointSpectrum.cyclic_approx
#print axioms XuGap.JointSpectrum.cyclic_invariant

end XuGap
