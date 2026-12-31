import ActualHalfDisjoinedCompletedMotion432
import ActualHalfDisjoinedLowerIso432
import ActualPrePointTransportRows432
import TargetReconstruction.Reconstruction.AxiomsWords

/-! Actual broad selected H and the old physical lower family read
ONE common normalized lower word. The existing old positive heat
and spatial unitary become the actual broad completed shift by
dense equality on the literal label embedding, not an independent
spectrum or a second Hilbert realization. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper GoT GoT.Theory Complex Filter TargetReconstruction.Periodic
open scoped Topology InnerProductSpace BigOperators
noncomputable section
variable {Vl Vh H1 H2 : Type}
  [AddCommGroup Vl] [Module ℂ Vl] [AddCommGroup Vh] [Module ℂ Vh]
  [NormedAddCommGroup H1] [InnerProductSpace ℂ H1] [CompleteSpace H1]
  [NormedAddCommGroup H2] [InnerProductSpace ℂ H2] [CompleteSpace H2]

def actualEmbedWord (j : Vl→ₗ[ℂ] Vh) (w : Word Vl) : Word Vh :=
  w.map fun e=>(j e.1,e.2)

theorem actualEmbedHalf (j : Vl→ₗ[ℂ] Vh) {w : Word Vl} (h : HalfDisjoined w) :
    HalfDisjoined (actualEmbedWord j w) := by
  refine ⟨⟨?_,List.pairwise_map.mpr h.1.2⟩,?_⟩
  · intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact h.1.1 f hf
  · intro e he x hx
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact h.2 f hf x hx

theorem actualEmbedMove (j : Vl→ₗ[ℂ] Vh) (a : Space) (w : Word Vl) :
    actualEmbedWord j (Point.move a w)=Point.move a (actualEmbedWord j w) := by
  simp only [actualEmbedWord,Point.move,List.map_map] <;> rfl

/-- Exact concrete bounded row equality on the common lower
physical words, then extend by density to all high states. -/
theorem actualHalfCommonRow
    (j : Vl→ₗ[ℂ] Vh) (oldVec : Word Vl→H1) (newVec : Word Vh→H2)
    (J : H1≃ₗᵢ[ℂ] H2)
    (hJ : ∀ w,HalfDisjoined w→J (oldVec w)=newVec (actualEmbedWord j w))
    (dense : DenseRange (Finsupp.linearCombination ℂ
      (fun w : HalfDisjoinedWord (V:=Vl)=>newVec (actualEmbedWord j w.val))))
    (a : Space) (ha : a 3≤0)
    (oldRow : BoundedRow H1) (newRow : BoundedRow H2)
    (oldRead : ∀ w,HalfDisjoined w→oldRow (oldVec w)=oldVec (Point.move a w))
    (newRead : ∀ w,HalfDisjoined w→newRow (newVec w)=newVec (Point.move a w)) :
    newRow=actualConjugateRow J oldRow := by
  have hword (w : HalfDisjoinedWord (V:=Vl)) :
      newRow (newVec (actualEmbedWord j w.val))=
        actualConjugateRow J oldRow (newVec (actualEmbedWord j w.val)) := by
    rw [newRead _ (actualEmbedHalf j w.2),actualConjugateRow_apply,
      ←hJ w.val w.2,J.symm_apply_apply,oldRead _ w.2,
      hJ _ (actualHalfMove a ha w.2),actualEmbedMove]
  have he : (newRow : H2→H2)=(actualConjugateRow J oldRow : H2→H2) :=
    dense.equalizer newRow.continuous (actualConjugateRow J oldRow).continuous (by
      funext x
      simp only [Function.comp_apply,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,hword])
  ext x
  exact congrFun he x

/-- Literal pinned old/new coordinate map: a target earlier vector
is old positive Euclidean time. All three spatial signs are the
actual pointEquiv, not inferred from a generic metric. -/
theorem actualEarlierFrame (t : ℝ≥0) :
    TargetReconstruction.Donor.pointEquiv ((t:ℝ) • LatticeDag.FieldNodes.e0)=
      actualEarlierVector t := by
  have h := TargetReconstruction.Donor.pointEquiv_move (0:E4) (t:ℝ)
  simpa [actualEarlierVector,e₃,sub_eq_add_neg] using h

theorem actualSpatialFrame (a : actualSpatialSub) :
    (TargetReconstruction.Donor.pointEquiv.symm a.val) 0=0 := by
  have h := TargetReconstruction.Donor.pointEquiv_time
    (TargetReconstruction.Donor.pointEquiv.symm a.val)
  rw [TargetReconstruction.Donor.pointEquiv.apply_symm_apply] at h
  have ha : a.val 3=0 := a.2
  linarith

/-- Once the actual old lower-family cone has supplied its heat
row and spatial translation read, they coincide with the concrete
completed broad motions. The spectral moments and sharp two-sided
rows use exactly this same H. -/
theorem actualHalfOldSpectrumBinding
    (j : Vl→ₗ[ℂ] Vh) (oldVec : Word Vl→H1) (newVec : Word Vh→H2)
    (J : H1≃ₗᵢ[ℂ] H2)
    (hJ : ∀ w,HalfDisjoined w→J (oldVec w)=newVec (actualEmbedWord j w))
    (dense : DenseRange (Finsupp.linearCombination ℂ
      (fun w : HalfDisjoinedWord (V:=Vl)=>newVec (actualEmbedWord j w.val))))
    (P : PoincareRep H1) (κ : ℝ→GoT.Test)
    (T : ℝ≥0→BoundedRow H2) (U : actualSpatialSub→BoundedRow H2)
    (oldTime : ∀ t : ℝ≥0,0<t→∀ w,HalfDisjoined w→
      Spectral.actualResidualOperator P κ [] ((t:ℝ),0) (oldVec w)=
        oldVec (Point.move (actualEarlierVector t) w))
    (oldSpace : ∀ a : actualSpatialSub,∀ w,HalfDisjoined w→
      P.trans (TargetReconstruction.Donor.pointEquiv.symm a.val) (oldVec w)=
        oldVec (Point.move a.val w))
    (newTime : ∀ t w,HalfDisjoined w→T t (newVec w)=newVec (Point.move (actualEarlierVector t) w))
    (newSpace : ∀ a w,HalfDisjoined w→U a (newVec w)=newVec (Point.move a.val w)) :
    (∀ t : ℝ≥0,0<t→T t=actualConjugateRow J
      (Spectral.actualResidualOperator P κ [] ((t:ℝ),0))) ∧
    (∀ a : actualSpatialSub,U a=actualConjugateRow J
      (P.trans (TargetReconstruction.Donor.pointEquiv.symm a.val)).toContinuousLinearEquiv.toContinuousLinearMap) := by
  constructor
  · intro t ht
    exact actualHalfCommonRow j oldVec newVec J hJ dense (actualEarlierVector t)
      (actualEarlierVectorHalf t) _ _ (oldTime t ht) (newTime t)
  · intro a
    exact actualHalfCommonRow j oldVec newVec J hJ dense a.val (le_of_eq a.2)
      _ _ (oldSpace a) (newSpace a)

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualHalfCommonRow
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualHalfOldSpectrumBinding
