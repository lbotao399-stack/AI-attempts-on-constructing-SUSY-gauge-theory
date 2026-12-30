import Regularity.Clifford
import Regularity.Modes

/-!
# The covariant Leibniz rule for the original winding and the four Fourier variables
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


open Finset
variable {v : Vec → Fiber}

def D (ε : ℝ) (v : Vec → Fiber) (x : Vec) :=
  ∑ i, G i (covariant ε v i x)

theorem Test.dirac (h : Test v) (ε : ℝ) : Test (D ε v) := by
  have a (i) := (h.derived ε i).cliff i
  refine ⟨ContDiff.sum fun i _ => (a i).smooth,?_⟩
  intro x j
  unfold D
  rw [map_sum]
  exact sum_congr rfl fun i _ => (a i).seam x j

theorem smooth_complex {f : Vec → ℂ} (p : ContDiff ℝ ∞ f) (q : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x => f x • v x) :=
  ((contDiff_smul (𝕜:=ℂ) (F:=Fiber)).restrict_scalars ℝ).comp (p.prodMk q)

theorem Test.multiply (h : Test v) {f : Vec → ℂ} (p : ContDiff ℝ ∞ f)
    (q : ∀ x i, f (x+e i) = f x) : Test (fun x => f x • v x) := by
  refine ⟨smooth_complex p h.smooth,?_⟩
  intro x i
  simp only [q x i,h.seam x i,map_smul]

theorem mode_smooth (k : Shift) : ContDiff ℝ ∞ (mode k) := by
  rw [show mode k = fun x => Complex.exp (tone k x) from funext (mode_exp k)]
  exact (tone k).contDiff.cexp

theorem Test.modulated (h : Test v) (k : Shift) : Test (fun x => mode k x • v x) :=
  h.multiply (mode_smooth k) (fun x i => by rw [mode,mode,wrap_axis])

theorem move (x : Vec) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => x+t • e i) (e i) 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (e i)).const_add x

theorem Leibniz (h : Test v) {f : Vec → ℂ} (p : ContDiff ℝ ∞ f)
    (q : ∀ x i, f (x+e i) = f x) (ε : ℝ) (i : Fin 4) (x : Vec) :
    covariant ε (fun y => f y • v y) i x =
      fderiv ℝ f x (e i) • v x + f x • covariant ε v i x := by
  have a := ((contDiff_infty_iff_fderiv.mp p).1 (x+(0:ℝ) • e i)).hasFDerivAt.comp_hasDerivAt
    0 (move x i)
  have b := a.smul (parallel_derivative ε h.twice i x)
  have d := parallel_derivative ε (h.multiply p q).twice i x
  have r : (fun t => parallel ε (fun y => f y • v y) i (x,t)) =
      fun t => (f ∘ (fun z => x + z • e i)) t • parallel ε v i (x,t) := by
    funext t
    simp only [Function.comp_apply,parallel_actual,map_smul]
  rw [r] at d
  simpa only [Function.comp_apply,parallel_zero,zero_smul,add_zero,add_comm] using d.unique b

theorem modulated_D (h : Test v) (k : Shift) (ε : ℝ) (x : Vec) :
    D ε (fun y => mode (-k) y • v y) x =
      mode (-k) x • D ε v x -
        ∑ i, (2*(Real.pi:ℂ)*Complex.I*(k i:ℂ)) • (mode (-k) x • G i (v x)) := by
  unfold D
  rw [Finset.smul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [Leibniz h (mode_smooth _) (fun y j => by rw [mode,mode,wrap_axis]),
    (mode_deriv _ _).fderiv,ContinuousLinearMap.smul_apply,tone_axis,
    Pi.neg_apply,Int.cast_neg,map_add,map_smul,map_smul,smul_eq_mul,smul_smul]
  rw [mul_neg,mul_neg,mul_comm (mode _ _),neg_smul,add_comm,sub_eq_add_neg]

#print axioms XuGap.MagneticGrid.Regularity.D
#print axioms XuGap.MagneticGrid.Regularity.Test.dirac
#print axioms XuGap.MagneticGrid.Regularity.smooth_complex
#print axioms XuGap.MagneticGrid.Regularity.Test.multiply
#print axioms XuGap.MagneticGrid.Regularity.mode_smooth
#print axioms XuGap.MagneticGrid.Regularity.Test.modulated
#print axioms XuGap.MagneticGrid.Regularity.move
#print axioms XuGap.MagneticGrid.Regularity.Leibniz
#print axioms XuGap.MagneticGrid.Regularity.modulated_D

end XuGap.MagneticGrid.Regularity
