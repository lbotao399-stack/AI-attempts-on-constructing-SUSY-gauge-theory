import ActualOldNativePathTaylor432

/-! Mixed ordered differences commute with the exact literal
physical Fourier integral. This is a path-word identity, not
only repeated differences in one coordinate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open MeasureTheory
open scoped Matrix

def actualOldPathComplexDifference432 {A:Type}(s:A→LiftVector)(μ:A)
    (f:LiftVector→Momentum→ℂ)(r:LiftVector):Momentum→ℂ:=f (r+s μ)-f r

def actualOldPathComplexOrdered432 {A:Type}(s:A→LiftVector):List A→
    (LiftVector→Momentum→ℂ)→LiftVector→Momentum→ℂ
  | [],f=>f
  | μ::rest,f=>actualOldPathComplexDifference432 s μ (actualOldPathComplexOrdered432 s rest f)

theorem actualOldPathComplexFourierOrdered432 {A:Type}(s:A→LiftVector)(d:List A)
    (f:LiftVector→Momentum→ℂ)(z:LiftVector)
    (h:∀r,IntegrableOn (fun p=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*f r p) physicalMomentumBox):
    (∀r,IntegrableOn (fun p=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*
      actualOldPathComplexOrdered432 s d f r p) physicalMomentumBox) ∧
    (∀r,actualOldPathOrderedDiff432 s d (fun r=>(actualPhysicalScalarComplexCoeff432 (f r) z).re) r=
      (actualPhysicalScalarComplexCoeff432 (actualOldPathComplexOrdered432 s d f r) z).re):=by
  induction d with
  | nil=>exact ⟨h,fun _=>rfl⟩
  | cons μ d ih=>
    obtain ⟨hI,hEq⟩:=ih
    constructor
    · intro r
      convert (hI (r+s μ)).sub (hI r) using 1
      funext p
      simp [actualOldPathComplexOrdered432,actualOldPathComplexDifference432,Pi.sub_apply,mul_sub]
    · intro r
      rw [actualOldPathOrderedDiff432,actualOldPathDiff432,hEq,hEq]
      exact (actualOldNativeRealFourierSub432 _ _ z (hI (r+s μ)) (hI r)).symm

def actualOldPositiveStepLift432(μ:Fin 4):LiftVector:=Pi.single μ 1

theorem actualOldPathA0MatrixDifference432(F:LiftVector→Momentum→Matrix (Fin 4) (Fin 4) ℂ)
    (d:List (Fin 4))(r:LiftVector)(a b:Fin 4):
    actualOldPathComplexOrdered432 actualOldPositiveStepLift432 d (fun r p=>F r p a b) r=
      (fun p=>actualOldA0OrderedFineDiff432 d (fun r=>F r p) r a b):=by
  induction d generalizing r with
  | nil=>rfl
  | cons μ d ih=>
    rw [actualOldPathComplexOrdered432,actualOldPathComplexDifference432,ih,ih]
    rfl

theorem actualOldPathTMatrixDifference432(F:LiftVector→Momentum→Matrix HistTwo HistTwo ℂ)
    (d:List (Fin 4))(r:LiftVector)(a b:HistTwo):
    actualOldPathComplexOrdered432 actualOldPositiveStepLift432 d (fun r p=>F r p a b) r=
      (fun p=>actualOldTOrderedFineDiff432 d (fun r=>F r p) r a b):=by
  induction d generalizing r with
  | nil=>rfl
  | cons μ d ih=>
    rw [actualOldPathComplexOrdered432,actualOldPathComplexDifference432,ih,ih]
    rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldPathComplexFourierOrdered432
#print axioms Step17Source.Occupied.Marked.actualOldPathA0MatrixDifference432
#print axioms Step17Source.Occupied.Marked.actualOldPathTMatrixDifference432
