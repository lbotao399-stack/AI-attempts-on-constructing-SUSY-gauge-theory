import RegularEdge
import RegularSpin

/-!
# All derivatives of the spin-color transport and the original Dirac expression
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}
open Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 (Mat diagonalRotation)
open XuGap.NativeMagneticNeutralLift947 (perturbPhi)
open XuGap.NativeMagneticSmoothPerturb947 (perturbPhi_contDiff_nat)
open XuGap.ActualFiniteSU2OverlapU01 (colorBasis)

theorem regular_rotate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Mat} {v : E → Fiber} (a : ContDiff ℝ ∞ A) (b : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x => rotate (A x) (v x)) := by
  have c : ContDiff ℝ ∞ (fun x => star (A x)) :=
    (starL' ℝ : Mat ≃L[ℝ] Mat).contDiff.comp a
  let F (x : E) (j : Fin 3) := ∑ k, (realCoeff j (A x * colorBasis k * star (A x)):ℂ) • v x k
  have h : ContDiff ℝ ∞ F := by
    refine contDiff_pi.mpr fun j => ?_
    unfold F
    refine ContDiff.sum fun k _ => ?_
    have l : ContDiff ℝ ∞ (fun x => v x k) :=
      ((PiLp.proj (𝕜:=ℂ) 2 (fun _ : Fin 3 => Spin) k).restrictScalars ℝ).contDiff.comp b
    have m : ContDiff ℝ ∞ (fun x => realCoeff j (A x * colorBasis k * star (A x))) :=
      (realCoeff j).contDiff.comp ((a.mul contDiff_const).mul c)
    simp only [Complex.coe_smul]
    exact m.smul l
  exact insertSpins.contDiff.comp h

theorem regular_parallel (ε : ℝ) (h : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (parallel ε f i) :=
  regular_rotate (regular_edge ε i)
    (h.comp (by fun_prop : ContDiff ℝ ∞ (fun p : Vec × ℝ => p.1+p.2 • e i)))

theorem regular_covariant (ε : ℝ) (h : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (covariant ε f i) := by
  have t : ContDiff ℝ ∞ (fun p => fderiv ℝ (parallel ε f i) p (0,1)) :=
    ((regular_parallel ε h i).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  exact t.comp (show ContDiff ℝ ∞ (fun x : Vec => (x,(0:ℝ))) by fun_prop)

theorem regular_dirac (ε : ℝ) (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (continuumDirac ε f) := by
  rw [show continuumDirac ε f = _ from funext (dirac_sum ε f)]
  exact ContDiff.sum fun i _ =>
    ((diracSpin i).restrictScalars ℝ).contDiff.comp (regular_covariant ε h i)

theorem regular_two (h : ContDiff ℝ ∞ f) : ContDiff ℝ 2 f := by
  simpa using contDiff_infty.mp h 2

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.regular_rotate
#print axioms XuGap.MagneticGrid.regular_parallel
#print axioms XuGap.MagneticGrid.regular_covariant
#print axioms XuGap.MagneticGrid.regular_dirac
#print axioms XuGap.MagneticGrid.regular_two
