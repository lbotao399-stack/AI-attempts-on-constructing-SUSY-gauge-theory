import XuGap.SliceApprox

/-!
# Locality of a bounded outer limit on each fixed input and its adjoint
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {e : GapScale} {r R : ℝ} {p : Bool} {D Y : ℝ → H →L[ℂ] H}
   {m : ℕ} {C : ℝ}

theorem SliceApprox.localized (a : SliceApprox X e r p D) (h : SliceGrowth D m C)
    (b : ContDiffBump (0:ℝ)) (hr : r+b.rOut ≤ R) :
    SliceLocalized S e X.ground h X.fields R p (timeBump b) := by
  obtain ⟨U,k,K,hu,g⟩ := a
  intro y v
  have ha := S.timeColumn_limit e X.ground h (fun n => (g n).1) hu (timeBump b) y
  have hd (j : ℕ) :
      Tendsto (fun n => adjointSlice (U n) (1+(j:ℝ))) atTop
        (𝓝 (adjointSlice D (1+(j:ℝ)))) :=
    (ContinuousLinearMap.adjoint.continuous.tendsto _).comp (hu j)
  have hb := S.timeColumn_limit e X.ground h.star (fun n => (g n).1.star)
    hd (timeBump b) y
  exact LocalVector.limit (fun n =>
    (Classical.choice (g n).2).localized (g n).1 b hr y v)
    (((continuous_id (X := H →L[ℂ] H)).clm_apply (continuous_const (y := v))).continuousAt.tendsto.comp ha)
    (((continuous_id (X := H →L[ℂ] H)).clm_apply (continuous_const (y := v))).continuousAt.tendsto.comp hb)

theorem SliceApprox.add (a : SliceApprox X e r p D) (b : SliceApprox X e r p Y) :
    SliceApprox X e r p (D+Y) := by
  obtain ⟨U,k,K,hu,g⟩ := a
  obtain ⟨V,l,L,hv,f⟩ := b
  refine ⟨U+V,max k l,K+L,fun j => (hu j).add (hv j),fun n => ?_⟩
  exact ⟨(g n).1.add (f n).1,⟨(Classical.choice (g n).2).add (Classical.choice (f n).2)⟩⟩

theorem SliceApprox.scale (a : SliceApprox X e r p D) (z : ℂ) :
    SliceApprox X e r p (z • D) := by
  obtain ⟨U,k,K,hu,g⟩ := a
  exact ⟨z • U,k,‖z‖*K,fun j => (hu j).const_smul z,fun n =>
    ⟨(g n).1.scale z,⟨(Classical.choice (g n).2).scale z⟩⟩⟩

#print axioms XuGap.SliceApprox.localized
#print axioms XuGap.SliceApprox.add
#print axioms XuGap.SliceApprox.scale

end XuGap
