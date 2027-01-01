import ActualPrePointCompleteMotion432
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The actual fixed lower-family and increasing high-family read
the same lower separated reflected words. Density on both sides
is the actual high generation theorem. The complete isometry and
target forward cone are transported without assuming point
smoothness, full reconstructed high spectrum, or a new vacuum. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper MeasureTheory Complex
open scoped InnerProductSpace BigOperators
noncomputable section
variable {F H1 H2 : Type} [AddCommGroup F] [Module ℂ F]
  [NormedAddCommGroup H1] [InnerProductSpace ℂ H1] [CompleteSpace H1]
  [NormedAddCommGroup H2] [InnerProductSpace ℂ H2] [CompleteSpace H2]

/-- Complete the actual common lower dense read. Its finite Gram
equality, not a pointwise field identification, determines the
unitary transport. -/
theorem actualCommonLowerIso
    (old : F→ₗ[ℂ] H1) (new : F→ₗ[ℂ] H2)
    (denseOld : DenseRange old) (denseNew : DenseRange new)
    (same : ∀ x y,⟪old x,old y⟫_ℂ=⟪new x,new y⟫_ℂ) :
    ∃ J : H1≃ₗᵢ[ℂ] H2,∀ x,J (old x)=new x := by
  have hn (x : F) : ‖old x‖=‖new x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner,norm_sq_eq_re_inner,same]
  let U : H1→L[ℂ] H2 := new.extendOfNorm old
  let V : H2→L[ℂ] H1 := old.extendOfNorm new
  have hb1 (x : F) : ‖new x‖≤1*‖old x‖ := by rw [one_mul,hn]
  have hb2 (x : F) : ‖old x‖≤1*‖new x‖ := by rw [one_mul,hn]
  have hU (x : F) : U (old x)=new x :=
    LinearMap.extendOfNorm_eq denseOld ⟨1,hb1⟩ x
  have hV (x : F) : V (new x)=old x :=
    LinearMap.extendOfNorm_eq denseNew ⟨1,hb2⟩ x
  have hUV : (V : H2→H1) ∘ U=id :=
    denseOld.equalizer (V.continuous.comp U.continuous) continuous_id (by
      funext x
      simp only [Function.comp_apply,hU,hV,id_eq])
  have hVU : (U : H1→H2) ∘ V=id :=
    denseNew.equalizer (U.continuous.comp V.continuous) continuous_id (by
      funext x
      simp only [Function.comp_apply,hV,hU,id_eq])
  have cU (x : H1) : ‖U x‖≤‖x‖ := by
    simpa only [one_mul] using LinearMap.norm_extendOfNorm_apply_le denseOld 1 hb1 x
  have cV (x : H2) : ‖V x‖≤‖x‖ := by
    simpa only [one_mul] using LinearMap.norm_extendOfNorm_apply_le denseNew 1 hb2 x
  let J : H1≃ₗᵢ[ℂ] H2 :=
    { toLinearEquiv :=
      { toFun := U
        invFun := V
        left_inv := congrFun hUV
        right_inv := congrFun hVU
        map_add' := U.map_add
        map_smul' := U.map_smul }
      norm_map' := fun x=>le_antisymm (cU x) (by
        have h := cV (U x)
        change ‖((V : H2→H1) ∘ U) x‖≤‖U x‖ at h
        rw [hUV] at h
        exact h) }
  exact ⟨J,hU⟩

/-- Exact literal lower word read on the two actual carriers. The
marking list is the old admitted word roster and the high image
of each word; equality for those actual reflected pair reads
extends to every finite linear combination. -/
theorem actualLowerWordIso
    {U : Type} [AddCommGroup U] [Module ℂ U]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (j : U→ₗ[ℂ] V) (oldVec : Word U→H1) (newVec : Word V→H2)
    (hGram : ∀ u v : PastWord (V:=U),
      ⟪oldVec u.val,oldVec v.val⟫_ℂ =
        ⟪newVec (u.val.map fun e=>(j e.1,e.2)),
         newVec (v.val.map fun e=>(j e.1,e.2))⟫_ℂ)
    (denseOld : DenseRange
      (Finsupp.linearCombination ℂ (fun w : PastWord (V:=U)=>oldVec w.val)))
    (denseHigh : DenseRange
      (Finsupp.linearCombination ℂ (fun w : PastWord (V:=U)=>
        newVec (w.val.map fun e=>(j e.1,e.2))))) :
    ∃ J : H1≃ₗᵢ[ℂ] H2,∀ w : Word U,Past w→
      J (oldVec w)=newVec (w.map fun e=>(j e.1,e.2)) := by
  let read1 : (PastWord (V:=U)→₀ℂ)→ₗ[ℂ] H1 :=
    Finsupp.linearCombination ℂ (fun w=>oldVec w.val)
  let read2 : (PastWord (V:=U)→₀ℂ)→ₗ[ℂ] H2 :=
    Finsupp.linearCombination ℂ (fun w=>newVec (w.val.map fun e=>(j e.1,e.2)))
  have same (x y : PastWord (V:=U)→₀ℂ) :
      ⟪read1 x,read1 y⟫_ℂ=⟪read2 x,read2 y⟫_ℂ := by
    simp only [read1,read2,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,
      inner_sum,inner_smul_left,inner_smul_right]
    refine Finset.sum_congr rfl fun u _=>Finset.sum_congr rfl fun v _=>?_
    rw [hGram]
  obtain ⟨J,hJ⟩ := actualCommonLowerIso read1 read2 denseOld denseHigh same
  refine ⟨J,?_⟩
  intro w hw
  simpa only [read1,read2,Finsupp.linearCombination_single,one_smul] using
    hJ (Finsupp.single (⟨w,hw⟩:PastWord (V:=U)) 1)

/-- Transport a lower-family continuous motion and the exact
completed new motion from the same dense common lower words.
The lower raw representative shift is one map on the common
word space, not two unrelated weak limits. -/
theorem actualCommonMotionIntertwines
    (old : F→ₗ[ℂ] H1) (new : F→ₗ[ℂ] H2)
    (denseOld : DenseRange old)
    (J : H1≃ₗᵢ[ℂ] H2) (hJ : ∀ x,J (old x)=new x)
    (T1 : H1→L[ℂ] H1) (T2 : H2→L[ℂ] H2)
    (shift : F→F)
    (h1 : ∀ x,T1 (old x)=old (shift x))
    (h2 : ∀ x,T2 (new x)=new (shift x)) :
    ∀ x,J (T1 x)=T2 (J x) := by
  have h : (J : H1→H2) ∘ T1 = (T2 : H2→H2) ∘ J :=
    denseOld.equalizer (J.continuous.comp T1.continuous)
      (T2.continuous.comp J.continuous) (by
        funext x
        simp only [Function.comp_apply,h1,hJ,h2])
  intro x
  exact congrFun h x

/-- The exact target forward-cone test integral is invariant under
the same-law lower-to-high isometry. Integrability is not silently
assumed: integral_comp_comm for linear isometries is unconditional. -/
theorem actualConeTransport
    (J : H1≃ₗᵢ[ℂ] H2)
    (U1 : Space→H1≃ₗᵢ[ℂ] H1) (U2 : Space→H2≃ₗᵢ[ℂ] H2)
    (intertwine : ∀ a x,U2 a (J x)=J (U1 a x))
    (cone : ForwardCone U1) : ForwardCone U2 := by
  intro f hf ψ
  obtain ⟨x,rfl⟩ := J.surjective ψ
  calc
    _ = ∫ a : Space,J (f a • U1 a x) := by
      apply integral_congr_ae
      filter_upwards [] with a
      rw [intertwine,map_smul]
    _ = J (∫ a : Space,f a • U1 a x) := J.toLinearIsometry.integral_comp_comm _
    _ = 0 := by rw [cone f hf x,map_zero]

/-- Define the full high translation motion by physical old-family
conjugation, hence cone is automatic on the actual new carrier.
Its heat and spatial parts are identified by the previous dense
word intertwining (no independent spectral ansatz). -/
def actualTransportedMotion (J : H1≃ₗᵢ[ℂ] H2)
    (U : Space→H1≃ₗᵢ[ℂ] H1) : Space→H2≃ₗᵢ[ℂ] H2 :=
  fun a => (J.symm.trans (U a)).trans J

theorem actualTransportedCone (J : H1≃ₗᵢ[ℂ] H2)
    (U : Space→H1≃ₗᵢ[ℂ] H1) (cone : ForwardCone U) :
    ForwardCone (actualTransportedMotion J U) := by
  apply actualConeTransport J U _ _ cone
  intro a x
  simp [actualTransportedMotion]

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualCommonLowerIso
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualCommonMotionIntertwines
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualConeTransport
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualTransportedCone
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualLowerWordIso
