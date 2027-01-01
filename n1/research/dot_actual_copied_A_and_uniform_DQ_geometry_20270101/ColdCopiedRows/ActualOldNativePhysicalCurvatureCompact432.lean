import ActualOldNativeCurvatureJetDeltaRebound432
import ActualOldCompactGivenMinSameRaw432
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Exact physical first curvature row is a continuous polynomial in the
actual signed stored forward/reverse SU2 links. It is bounded on the
fixed physical compact configuration space. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFrameRowMinimizer851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldNativeStepJetContinuous432(X:Link n→Mat2)(x:Site n)(s:Step)(k:ℕ):
    Continuous (fun U:Config n=>stepJet U X x s k):=by
  cases s with
  | inl j=>
    exact continuous_const.mul (actualOldCompactFundamentalContinuous432.comp (continuous_apply (x,j)))
  | inr j=>
    exact (actualOldCompactFundamentalContinuous432.comp (continuous_apply (retreat x j,j)).inv).mul continuous_const

theorem actualOldNativePathJetContinuous432(X:Link n→Mat2)(x:Site n)(p:List Step)(k:ℕ):
    Continuous (fun U:Config n=>pathJet U X x p k):=by
  induction p generalizing x k with
  | nil=>exact continuous_const
  | cons s p ih=>
    simp only [pathJet]
    apply continuous_finsetSum
    intro j _
    have hc:Continuous (fun _:Config n=>(Nat.choose k j:ℂ)):=continuous_const
    exact hc.smul ((actualOldNativeStepJetContinuous432 X x s j).mul (ih (stepEnd x s) (k-j)))

theorem actualOldColorCoeffContinuous432(c:Fin 3):
    Continuous (fun X:Mat2=>colorCoeff X c):=by
  have h:∀i j:Fin 2,Continuous (fun X:Mat2=>X i j):=fun i j=> (continuous_apply j).comp (continuous_apply i)
  have h0:=fun X:Mat2=>(colorCoeff_formula X).1
  have h1:=fun X:Mat2=>(colorCoeff_formula X).2.1
  have h2:=fun X:Mat2=>(colorCoeff_formula X).2.2
  have hc:c=0∨c=1∨c=2:=by omega
  rcases hc with hc|hc|hc
  · rw [hc]
    simp_rw [h0]
    exact ((Complex.continuous_im.comp (h 0 1)).add (Complex.continuous_im.comp (h 1 0))).div_const 2
  · rw [hc]
    simp_rw [h1]
    exact ((Complex.continuous_re.comp (h 0 1)).sub (Complex.continuous_re.comp (h 1 0))).div_const 2
  · rw [hc]
    simp_rw [h2]
    exact ((Complex.continuous_im.comp (h 0 0)).sub (Complex.continuous_im.comp (h 1 1))).div_const 2

theorem actualOldNativeCurvatureJetContinuous432(x:Site n)(μ ν:Fin 4)(e:Link n)(c c':Fin 3):
    Continuous (fun U:Config n=>actualNativeCurvatureJet U x μ ν e c c'):=by
  exact (actualOldColorCoeffContinuous432 c').comp
    (actualOldNativePathJetContinuous432 (oneStoredColor e c) x (nativeSelectedFaceRoute μ ν) 1)

theorem actualOldNativeCurvatureJetFixedBound432(x:Site n)(μ ν:Fin 4)(e:Link n)(c c':Fin 3):
    ∃B:ℝ,0≤B∧∀U:Config n,|actualNativeCurvatureJet U x μ ν e c c'|≤B:=by
  have h:Continuous (fun U:Config n=>|actualNativeCurvatureJet U x μ ν e c c'|):=
    (actualOldNativeCurvatureJetContinuous432 x μ ν e c c').abs
  obtain ⟨B,hB⟩:BddAbove (Set.range (fun U:Config n=>|actualNativeCurvatureJet U x μ ν e c c'|)):=
    (isCompact_range h).bddAbove
  exact ⟨max B 0,le_max_right _ _,fun U=>(hB ⟨U,rfl⟩).trans (le_max_left _ _)⟩
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeCurvatureJetContinuous432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeCurvatureJetFixedBound432
