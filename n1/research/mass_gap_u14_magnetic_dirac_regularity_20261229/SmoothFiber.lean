import Regularity.SmoothMatrix
import CovariantSeam

/-!
# Smooth test sections are closed under the original adjoint covariant derivative
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)


theorem rotate_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → Fiber} (p : ContDiff ℝ ∞ v) {M : E → Mat} (q : ContDiff ℝ ∞ M) :
    ContDiff ℝ ∞ (fun x => rotate (M x) (v x)) := by
  have s : ContDiff ℝ ∞ (fun x => star (M x)) := (starL' ℝ : Mat ≃L[ℝ] Mat).contDiff.comp q
  let k (x : E) (j : Fin 3) := ∑ l, (realCoeff j (M x * colorBasis l * star (M x)):ℂ) • v x l
  have t : ContDiff ℝ ∞ k := by
    apply contDiff_pi.mpr
    intro j
    apply ContDiff.sum
    intro i _
    have a : ContDiff ℝ ∞ (fun x => M x * colorBasis i * star (M x)) :=
      (q.mul contDiff_const).mul s
    have b : ContDiff ℝ ∞ (fun x => v x i) :=
      ((PiLp.proj (𝕜:=ℂ) 2 (fun _ : Fin 3 => Spin) i).restrictScalars ℝ).contDiff.comp p
    simp only [Complex.coe_smul]
    exact ((realCoeff j).contDiff.comp a).smul b
  exact insertSpins.contDiff.comp t

theorem twist_smooth (k : Shift) {v : Vec → Fiber} (h : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x => fiberAct (twistRead k x) (v x)) := by
  have a : ContDiff ℝ ∞ (fun x => theta (winding k) (reflected x)) := by
    apply ContDiff.comp (g:=theta (winding k)) _ reflection_smooth
    unfold theta
    fun_prop
  have b := rotate_smooth h (rotation_smooth.comp a)
  convert b using 1
  funext x
  exact (rotate_actual (rotation k x) (NativePSU2947.Omega_SU _ _) (v x)).symm

structure Test (v : Vec → Fiber) : Prop where
  smooth : ContDiff ℝ ∞ v
  seam : periodicColor v

variable {v : Vec → Fiber}

theorem Test.twice (p : Test v) : ContDiff ℝ 2 v :=
  by simpa using (contDiff_infty.mp p.smooth 2)

theorem Test.derived (p : Test v) (ε : ℝ) (i : Fin 4) : Test (covariant ε v i) := by
  refine ⟨?_,covariant_seam ε p.twice p.seam i⟩
  have b : ContDiff ℝ ∞ (fun x : Vec × ℝ => v (x.1+x.2 • e i)) :=
    p.smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun x : Vec × ℝ => x.1+x.2 • e i))
  have d : ContDiff ℝ ∞ (parallel ε v i) := rotate_smooth b (matrix_edge ε i)
  have c : ContDiff ℝ ∞ (fun y => fderiv ℝ (parallel ε v i) y (0,1)) :=
    (contDiff_infty_iff_fderiv.mp d).2.clm_apply contDiff_const
  exact c.comp (show ContDiff ℝ ∞ (fun x : Vec => (x,(0:ℝ))) by fun_prop)

#print axioms XuGap.MagneticGrid.Regularity.rotate_smooth
#print axioms XuGap.MagneticGrid.Regularity.twist_smooth
#print axioms XuGap.MagneticGrid.Regularity.Test
#print axioms XuGap.MagneticGrid.Regularity.Test.twice
#print axioms XuGap.MagneticGrid.Regularity.Test.derived

end XuGap.MagneticGrid.Regularity
