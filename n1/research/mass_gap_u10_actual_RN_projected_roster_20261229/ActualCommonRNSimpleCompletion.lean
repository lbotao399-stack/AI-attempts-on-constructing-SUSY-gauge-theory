import XuGap.ActualCommonRNSimpleAtom
import Mathlib.LinearAlgebra.Isomorphisms
noncomputable section
open Set MeasureTheory UniformSpace
open scoped InnerProductSpace BigOperators
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (w:ℕ→H)

/-- The simple-section quotient by the zero Gram norm is realized as
the range of literal physical evaluation. The preceding exact integrated
Gram identity proves that its kernel is precisely the RN radical. -/
def actualRNSimpleQuotient : Submodule ℂ H:=
  LinearMap.range (actualRNSimpleEval p w)

def actualRNSimpleQuotientMap:
    ((ActualRNSimpleIndex Λ→₀ℂ) ⧸ LinearMap.ker (actualRNSimpleEval p w)) ≃ₗ[ℂ]
      actualRNSimpleQuotient p w :=
  (actualRNSimpleEval p w).quotKerEquivRange

include P in
theorem actualRNSimpleQuotient_dense
    (hDense:Dense (↑(Submodule.span ℂ (range w)):Set H)):
    Dense (↑(actualRNSimpleQuotient p w):Set H):=by
  apply hDense.mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine ⟨Finsupp.single (⟨univ,MeasurableSet.univ⟩,i) 1,?_⟩
  simp [actualRNSimpleEval,Finsupp.linearCombination_single,P.one]

/-- Completion of the RN normed simple-section quotient, with the
exact same physical H on the target side. -/
abbrev actualRNSimpleHilbert:=Completion (actualRNSimpleQuotient p w)

def actualRNSimpleCompletedEval:actualRNSimpleHilbert p w→H :=
  Completion.extension (fun u:actualRNSimpleQuotient p w=>(u:H))

theorem actualRNSimpleCompletedEval_isometry:Isometry (actualRNSimpleCompletedEval p w):=
  (isometry_subtype_coe : Isometry (fun u:actualRNSimpleQuotient p w=>(u:H))).completion_extension

omit [CompleteSpace H] in
theorem actualRNSimpleCompletedEval_coe (u:actualRNSimpleQuotient p w):
    actualRNSimpleCompletedEval p w (u:actualRNSimpleHilbert p w)=u:=by
  unfold actualRNSimpleCompletedEval
  exact Completion.extension_coe ((isometry_subtype_coe : Isometry (fun u:actualRNSimpleQuotient p w=>(u:H))).uniformContinuous) _

include P in
theorem actualRNSimpleCompletedEval_onto
    (hDense:Dense (↑(Submodule.span ℂ (range w)):Set H)):
    Function.Surjective (actualRNSimpleCompletedEval p w):=by
  have hI:=actualRNSimpleCompletedEval_isometry p w
  have hc:IsClosed (range (actualRNSimpleCompletedEval p w)):=hI.isClosedEmbedding.isClosed_range
  have hsub:(↑(actualRNSimpleQuotient p w):Set H)⊆range (actualRNSimpleCompletedEval p w):=by
    intro v hv
    exact ⟨(⟨v,hv⟩:actualRNSimpleQuotient p w),actualRNSimpleCompletedEval_coe p w _⟩
  intro v
  exact closure_minimal hsub hc (actualRNSimpleQuotient_dense p P w hDense v)

def actualRNSimpleCompletedLinearIso:actualRNSimpleHilbert p w→ₗᵢ[ℂ]H where
  toFun:=actualRNSimpleCompletedEval p w
  map_add' x y:=by
    refine Completion.induction_on₂ (p:=fun a b=>actualRNSimpleCompletedEval p w (a+b)=actualRNSimpleCompletedEval p w a+actualRNSimpleCompletedEval p w b) x y ?_ ?_
    · exact isClosed_eq
        ((actualRNSimpleCompletedEval_isometry p w).continuous.comp continuous_add)
        (((actualRNSimpleCompletedEval_isometry p w).continuous.comp continuous_fst).add
          ((actualRNSimpleCompletedEval_isometry p w).continuous.comp continuous_snd))
    · intro a b
      rw [←Completion.coe_add,actualRNSimpleCompletedEval_coe,actualRNSimpleCompletedEval_coe,
        actualRNSimpleCompletedEval_coe]
      rfl
  map_smul' r x:=by
    refine Completion.induction_on (p:=fun a=>actualRNSimpleCompletedEval p w (r•a)=r•actualRNSimpleCompletedEval p w a) x ?_ ?_
    · exact isClosed_eq
       ((actualRNSimpleCompletedEval_isometry p w).continuous.comp (continuous_const_smul r))
       ((actualRNSimpleCompletedEval_isometry p w).continuous.const_smul r)
    · intro a
      rw [←Completion.coe_smul,actualRNSimpleCompletedEval_coe,actualRNSimpleCompletedEval_coe]
      rfl
  norm_map' x:=by
    have hh:actualRNSimpleCompletedEval p w 0=0:=by
      rw [←Completion.coe_zero,actualRNSimpleCompletedEval_coe]
      rfl
    simpa only [dist_zero_right,hh] using (actualRNSimpleCompletedEval_isometry p w).dist_eq x 0

include P in
/-- Genuine onto isometry after Hilbert completing the literal simple
RN sections. No second candidate physical Hilbert space used. -/
def actualRNSimpleCompletedEquiv
    (hDense:Dense (↑(Submodule.span ℂ (range w)):Set H)):
    actualRNSimpleHilbert p w≃ₗᵢ[ℂ]H:=
  LinearIsometryEquiv.ofSurjective (actualRNSimpleCompletedLinearIso p w)
    (actualRNSimpleCompletedEval_onto p P w hDense)

#print axioms XuGap.actualRNSimpleQuotientMap
#print axioms XuGap.actualRNSimpleQuotient_dense
#print axioms XuGap.actualRNSimpleCompletedEval_isometry
#print axioms XuGap.actualRNSimpleCompletedEval_onto
#print axioms XuGap.actualRNSimpleCompletedEquiv
end XuGap
