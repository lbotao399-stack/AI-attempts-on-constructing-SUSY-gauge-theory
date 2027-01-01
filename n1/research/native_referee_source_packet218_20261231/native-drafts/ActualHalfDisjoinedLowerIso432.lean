import ActualPrePointLowerCone432
import ActualHalfDisjoinedOSCore432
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

/-- Exact literal lower word read on the two actual carriers. The
marking list is the old admitted word roster and the high image
of each word; equality for those actual reflected pair reads
extends to every finite linear combination. -/
theorem actualHalfLowerWordIso
    {U : Type} [AddCommGroup U] [Module ℂ U]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (j : U→ₗ[ℂ] V) (oldVec : Word U→H1) (newVec : Word V→H2)
    (hGram : ∀ u v : HalfDisjoinedWord (V:=U),
      ⟪oldVec u.val,oldVec v.val⟫_ℂ =
        ⟪newVec (u.val.map fun e=>(j e.1,e.2)),
         newVec (v.val.map fun e=>(j e.1,e.2))⟫_ℂ)
    (denseOld : DenseRange
      (Finsupp.linearCombination ℂ (fun w : HalfDisjoinedWord (V:=U)=>oldVec w.val)))
    (denseHigh : DenseRange
      (Finsupp.linearCombination ℂ (fun w : HalfDisjoinedWord (V:=U)=>
        newVec (w.val.map fun e=>(j e.1,e.2))))) :
    ∃ J : H1≃ₗᵢ[ℂ] H2,∀ w : Word U,HalfDisjoined w→
      J (oldVec w)=newVec (w.map fun e=>(j e.1,e.2)) := by
  let read1 : (HalfDisjoinedWord (V:=U)→₀ℂ)→ₗ[ℂ] H1 :=
    Finsupp.linearCombination ℂ (fun w=>oldVec w.val)
  let read2 : (HalfDisjoinedWord (V:=U)→₀ℂ)→ₗ[ℂ] H2 :=
    Finsupp.linearCombination ℂ (fun w=>newVec (w.val.map fun e=>(j e.1,e.2)))
  have same (x y : HalfDisjoinedWord (V:=U)→₀ℂ) :
      ⟪read1 x,read1 y⟫_ℂ=⟪read2 x,read2 y⟫_ℂ := by
    simp only [read1,read2,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,
      inner_sum,inner_smul_left,inner_smul_right]
    refine Finset.sum_congr rfl fun u _=>Finset.sum_congr rfl fun v _=>?_
    rw [hGram]
  obtain ⟨J,hJ⟩ := actualCommonLowerIso read1 read2 denseOld denseHigh same
  refine ⟨J,?_⟩
  intro w hw
  simpa only [read1,read2,Finsupp.linearCombination_single,one_smul] using
    hJ (Finsupp.single (⟨w,hw⟩:HalfDisjoinedWord (V:=U)) 1)


end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualHalfLowerWordIso
