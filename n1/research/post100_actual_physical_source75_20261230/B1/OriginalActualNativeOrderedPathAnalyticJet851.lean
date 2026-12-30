import OriginalActualNativeSignedRootedPredictor851
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
namespace XuGap.ActualNativeOrderedPathAnalyticJet851
open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851 ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators
noncomputable section
local instance : NormedRing Mat2 := Matrix.linftyOpNormedRing
local instance : NormedAlgebra ℝ Mat2 := Matrix.linftyOpNormedAlgebra
variable {n : ℕ} [NeZero n]

/-- Actual left native exponential perturbation V(t)=exp(tX)U.
The inverse physical stored-link curve is U* exp(-tX), at the preceding
positive native link when traversed backward. -/
def stepCurve (U : Config n) (X : Link n→Mat2) (x : Site n)
    (s : Step) (t : ℝ) : Mat2 :=
  match s with
  | .inl j => NormedSpace.exp ℝ (t • X (x,j)) * fundamental (U (x,j))
  | .inr j => star (fundamental (U (retreat x j,j))) *
      NormedSpace.exp ℝ (t • (-X (retreat x j,j)))

def stepBase (U : Config n) (x : Site n) (s : Step) : Mat2 :=
  match s with
  | .inl j => fundamental (U (x,j))
  | .inr j => star (fundamental (U (retreat x j,j)))

def stepTangent (U : Config n) (X : Link n→Mat2) (x : Site n) (s : Step) : Mat2 :=
  match s with
  | .inl j => X (x,j)*fundamental (U (x,j))
  | .inr j => -(star (fundamental (U (retreat x j,j))) * X (retreat x j,j))

theorem stepCurve_zero (U : Config n) (X : Link n→Mat2) (x : Site n) (s : Step) :
    stepCurve U X x s 0 =stepBase U x s := by
  rcases s with j|j <;> simp [stepCurve,stepBase,NormedSpace.exp_zero]

/-- Actual analytic derivative, not merely a formal insertion identity.
For native actual Lie X, this is the original group left exponential
curve written in matrix coordinates. -/
theorem stepCurve_hasDerivAt (U : Config n) (X : Link n→Mat2) (x : Site n) (s : Step) :
    HasDerivAt (stepCurve U X x s) (stepTangent U X x s) (0:ℝ) := by
  rcases s with j|j
  · have h := (hasDerivAt_exp_smul_const' (𝕂:=ℝ) (X (x,j)) 0).mul_const
        (fundamental (U (x,j)))
    simpa [stepCurve,stepTangent,NormedSpace.exp_zero] using h
  · change HasDerivAt (fun t:ℝ=>star (fundamental (U (retreat x j,j))) *
        NormedSpace.exp ℝ (t • (-X (retreat x j,j))))
        (-(star (fundamental (U (retreat x j,j))) * X (retreat x j,j))) (0:ℝ)
    have h := (hasDerivAt_exp_smul_const' (𝕂:=ℝ) (-X (retreat x j,j)) 0).const_mul
        (star (fundamental (U (retreat x j,j))))
    simpa [NormedSpace.exp_zero,Matrix.mul_neg] using h

/-- Exact native signed path analytic curve, retaining each ordered
physical occurrence (including repeated links). -/
def pathCurve (U : Config n) (X : Link n→Mat2) (x : Site n)
    (p : List Step) (t : ℝ) : Mat2 :=
  match p with
  | [] => 1
  | s::q => stepCurve U X x s t * pathCurve U X (stepEnd x s) q t

def pathBase (U : Config n) (x : Site n) (p : List Step) : Mat2 :=
  match p with
  | [] => 1
  | s::q => stepBase U x s * pathBase U (stepEnd x s) q

def pathTangent (U : Config n) (X : Link n→Mat2) (x : Site n) (p : List Step) : Mat2 :=
  match p with
  | [] => 0
  | s::q => stepTangent U X x s * pathBase U (stepEnd x s) q +
      stepBase U x s * pathTangent U X (stepEnd x s) q

theorem pathCurve_zero (U : Config n) (X : Link n→Mat2) (x : Site n) (p : List Step) :
    pathCurve U X x p 0=pathBase U x p := by
  induction p generalizing x with
  | nil => rfl
  | cons s q ih =>
    simp only [pathCurve,pathBase,stepCurve_zero,ih]

theorem pathCurve_hasDerivAt (U : Config n) (X : Link n→Mat2) (x : Site n) (p : List Step) :
    HasDerivAt (pathCurve U X x p) (pathTangent U X x p) (0:ℝ) := by
  induction p generalizing x with
  | nil => simpa [pathCurve,pathTangent] using (hasDerivAt_const (0:ℝ) (1:Mat2))
  | cons s q ih =>
    have h := (stepCurve_hasDerivAt U X x s).mul (ih (stepEnd x s))
    simpa [pathCurve,pathTangent,stepCurve_zero,pathCurve_zero] using h

/-- Original positive plaquette is exactly the four ordered signed
native steps j,i,-j,-i, not a continuum infinitesimal replacement. -/
def plaqueSteps (j i : Fin 4) : List Step :=
  [Sum.inl j,Sum.inl i,Sum.inr j,Sum.inr i]

theorem plaqueBase (U : Config n) (x : Site n) (j i : Fin 4) :
    pathBase U x (plaqueSteps j i)=plaquette U x j i := by
  simp only [plaqueSteps,pathBase,stepBase,stepEnd,retreat_advance,Matrix.mul_one,plaquette]
  rw [advance_comm x j i,retreat_advance]
  simp only [retreat_advance]
  noncomm_ring

theorem plaqueCurve_hasDerivAt (U : Config n) (X : Link n→Mat2) (x : Site n) (j i : Fin 4) :
    HasDerivAt (pathCurve U X x (plaqueSteps j i))
      (pathTangent U X x (plaqueSteps j i)) (0:ℝ) :=
  pathCurve_hasDerivAt U X x (plaqueSteps j i)

end
end XuGap.ActualNativeOrderedPathAnalyticJet851
#print axioms XuGap.ActualNativeOrderedPathAnalyticJet851.stepCurve_zero
#print axioms XuGap.ActualNativeOrderedPathAnalyticJet851.stepCurve_hasDerivAt
#print axioms XuGap.ActualNativeOrderedPathAnalyticJet851.pathCurve_zero
#print axioms XuGap.ActualNativeOrderedPathAnalyticJet851.pathCurve_hasDerivAt
#print axioms XuGap.ActualNativeOrderedPathAnalyticJet851.plaqueBase
#print axioms XuGap.ActualNativeOrderedPathAnalyticJet851.plaqueCurve_hasDerivAt
