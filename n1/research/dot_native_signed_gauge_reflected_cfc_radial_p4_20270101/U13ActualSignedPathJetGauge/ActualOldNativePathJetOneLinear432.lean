import ActualOldNativePhysicalPauliCurvatureJet432
/-! Exact original signed path first jet complex linearity in stored
matrix insertions, including negative predecessor and all repeats. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeAdjointPathLipschitz851
open scoped Matrix BigOperators
set_option maxHeartbeats 1500000
variable {n:ℕ}[NeZero n]
theorem actualOldNativePathJetOneAdd432(U:Config n)(X Y:Link n→Mat2)(x:Site n)(p:List Step):
    pathJet U (X+Y) x p 1=pathJet U X x p 1+pathJet U Y x p 1:=by
  induction p generalizing x with
  | nil=>simp [pathJet]
  | cons s p ih=>
    rw [actualOldPathJetConsOne432,actualOldPathJetConsOne432,actualOldPathJetConsOne432,ih,
      actualOldNativePathJetZeroInput432 U (X+Y) X (stepEnd x s) p,
      actualOldNativePathJetZeroInput432 U Y X (stepEnd x s) p]
    cases s <;> simp [stepJet] <;> noncomm_ring

theorem actualOldNativePathJetOneSmul432(U:Config n)(X:Link n→Mat2)(a:ℂ)(x:Site n)(p:List Step):
    pathJet U (a•X) x p 1=a•pathJet U X x p 1:=by
  induction p generalizing x with
  | nil=>simp [pathJet]
  | cons s p ih=>
    rw [actualOldPathJetConsOne432,actualOldPathJetConsOne432,ih,
      actualOldNativePathJetZeroInput432 U (a•X) X (stepEnd x s) p]
    cases s <;> simp [stepJet,smul_mul_assoc,mul_smul_comm,smul_add,smul_neg]

def actualOldNativePathJetOneLinear432(U:Config n)(x:Site n)(p:List Step):(Link n→Mat2)→ₗ[ℂ]Mat2 where
  toFun X:=pathJet U X x p 1
  map_add':=fun X Y=>actualOldNativePathJetOneAdd432 U X Y x p
  map_smul':=fun a X=>actualOldNativePathJetOneSmul432 U X a x p

theorem actualOldNativeOneStoredGaugeExpansion432(g:Site n→SU2)(e:Link n)(c:Fin 3):
    actualOldJetGaugeTangent432 g (oneStoredColor e c)=
      ∑ k:Fin 3,(adjColor (g e.1) k c:ℂ)•oneStoredColor e k:=by
  funext l
  unfold actualOldJetGaugeTangent432 oneStoredColor
  by_cases h:l=e
  · subst l;simp only [if_true,Finset.sum_apply,Pi.smul_apply]
    rw [fund_inv,adjoint_expand]
  · simp [h]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePathJetOneAdd432
#print axioms Step17Source.Occupied.Marked.actualOldNativePathJetOneSmul432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOneStoredGaugeExpansion432
