import OriginalActualNativePathJetPrice851
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic
/-! Actual previously generated signed fundamental path jet is
literally the derivative of the physical left tangent curve. Reverse
steps use their true stored predecessor and right minus generator. -/
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace XuGap.OriginalActualNativePathJetDerivative432
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
 ActualNativeSignedRootedPredictor851 ActualNativeSignedPathStokes948
 ActualNativePathJetPrice851
variable {n:ℕ} [NeZero n]

theorem actual_step_zero (U:Config n) (X:Link n→Mat2) (x:Site n) (s:Step):
    stepJet U X x s 0=fundamental (stepUnit U x s):=by
  cases s with
  | inl j=>simp [stepJet,stepUnit]
  | inr j=>simp [stepJet,stepUnit]

theorem actual_step_curve (U:ℝ→Config n) (X:Link n→Mat2) (t:ℝ)
    (hX:∀ l,star (X l)= -(X l))
    (h:∀ l,HasDerivAt (fun s=>fundamental (U s l)) (X l*fundamental (U t l)) t)
    (x:Site n) (s:Step):
    HasDerivAt (fun u=>fundamental (stepUnit (U u) x s))
      (stepJet (U t) X x s 1) t:=by
  cases s with
  | inl j=>simpa [stepUnit,stepJet] using h (x,j)
  | inr j=>
    have hd:HasDerivAt (fun u=>star (fundamental (U u (retreat x j,j))))
        (star (X (retreat x j,j)*fundamental (U t (retreat x j,j)))) t:=
      (h (retreat x j,j)).star
    simpa only [stepUnit,stepJet,pow_one,fund_inv,StarMul.star_mul,hX] using hd

theorem actual_path_zero (U:Config n) (X:Link n→Mat2) (x:Site n) (p:List Step):
    pathJet U X x p 0=fundamental (signedTransport U x p):=by
  induction p generalizing x with
  | nil=>simp [pathJet,signedTransport,fund_one]
  | cons s p ih=>
    simp [pathJet,signedTransport,actual_step_zero,ih,fund_mul]

theorem actual_path_one_cons (U:Config n) (X:Link n→Mat2) (x:Site n) (s:Step) (p:List Step):
    pathJet U X x (s::p) 1=
      stepJet U X x s 1*pathJet U X (stepEnd x s) p 0+
      stepJet U X x s 0*pathJet U X (stepEnd x s) p 1:=by
  simp [pathJet,Finset.sum_range_succ,add_comm]

theorem actual_path_curve (U:ℝ→Config n) (X:Link n→Mat2) (t:ℝ)
    (hX:∀ l,star (X l)= -(X l))
    (h:∀ l,HasDerivAt (fun s=>fundamental (U s l)) (X l*fundamental (U t l)) t)
    (x:Site n) (p:List Step):
    HasDerivAt (fun u=>fundamental (signedTransport (U u) x p))
      (pathJet (U t) X x p 1) t:=by
  induction p generalizing x with
  | nil=>simpa [signedTransport,pathJet,fund_one] using hasDerivAt_const t (1:Mat2)
  | cons s p ih=>
    have h1:=actual_step_curve U X t hX h x s
    have h2:=ih (stepEnd x s)
    rw [actual_path_one_cons,actual_path_zero,actual_step_zero]
    simp only [signedTransport,fund_mul]
    exact h1.mul h2

end XuGap.OriginalActualNativePathJetDerivative432
#print axioms XuGap.OriginalActualNativePathJetDerivative432.actual_step_zero
#print axioms XuGap.OriginalActualNativePathJetDerivative432.actual_step_curve
#print axioms XuGap.OriginalActualNativePathJetDerivative432.actual_path_zero
#print axioms XuGap.OriginalActualNativePathJetDerivative432.actual_path_one_cons
#print axioms XuGap.OriginalActualNativePathJetDerivative432.actual_path_curve
