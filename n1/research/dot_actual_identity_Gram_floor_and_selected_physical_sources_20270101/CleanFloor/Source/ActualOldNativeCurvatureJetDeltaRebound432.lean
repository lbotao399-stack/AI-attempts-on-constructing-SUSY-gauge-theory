import ActualOldNativeLocalPathJetDeltaRebound432
import ActualOldNativeColorCoeffNormRebound432
import ActualOldNativeDirectFaceReadCoreRebound432

/-! Literal actual selected fine curvature jet core split from
ActualCompoundSelectedCurvatureJet432. The same actual old read
roster (not a doubled coordinate) and same native first pathJet
supply an original fixed local numerical difference. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeAdjointPathLipschitz851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {n:ℕ}[NeZero n]

def oneStoredColor (e:Link n)(c:Fin 3)(l:Link n):Mat2:=
  if l=e then colorBasis c else 0

def actualNativeCurvatureJet (U:Config n)(x:Site n)(μ ν:Fin 4)(e:Link n)(c c':Fin 3):ℝ:=
  colorCoeff (pathJet U (oneStoredColor e c) x (nativeSelectedFaceRoute μ ν) 1) c'

theorem actualOldJetReadEqPhysical432(x:Site n)(p:List Step):
    actualOldJetStoredReads432 x p=routeStoredLinks x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [actualOldJetStoredReads432,routeStoredLinks,ih]
    cases s <;> rfl

theorem actualOldNativeCurvatureJetDelta432(U V:Config n)(x:Site n)(μ ν:Fin 4)(e:Link n)(c c':Fin 3)(ε:ℝ)
    (hε:0≤ε)
    (h:∀l∈routeStoredLinks x (nativeSelectedFaceRoute μ ν),
      ‖fundamental (U l)-fundamental (V l)‖≤ε ∧
      ‖fundamental ((U l)⁻¹)-fundamental ((V l)⁻¹)‖≤ε):
    |actualNativeCurvatureJet U x μ ν e c c'-actualNativeCurvatureJet V x μ ν e c c'|≤16*ε:=by
  have hX:∀l,‖oneStoredColor e c l‖≤(1:ℝ):=by
    intro l
    by_cases he:l=e <;> simp [oneStoredColor,he,physicalColorBasisNorm]
  have hd:=actualOldLocalPathJetDeltaOne432 U V (oneStoredColor e c) x
    (nativeSelectedFaceRoute μ ν) 1 ε (by norm_num) hε hX
    (by rwa [actualOldJetReadEqPhysical432])
  have hcd:=actualOldColorCoeffNorm432
    (pathJet U (oneStoredColor e c) x (nativeSelectedFaceRoute μ ν) 1-
      pathJet V (oneStoredColor e c) x (nativeSelectedFaceRoute μ ν) 1) c'
  have hs:∀A B:Mat2,colorCoeff (A-B) c'=colorCoeff A c'-colorCoeff B c':=by
    intro A B
    have he:=colorCoeff_add (A-B) B c'
    rw [sub_add_cancel] at he
    linarith
  rw [hs] at hcd
  unfold actualNativeCurvatureJet
  exact hcd.trans (by norm_num [nativeSelectedFaceRoute] at hd ⊢; exact hd)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeCurvatureJetDelta432
