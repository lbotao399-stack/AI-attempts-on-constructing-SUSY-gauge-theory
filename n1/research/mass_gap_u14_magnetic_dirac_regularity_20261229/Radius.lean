import Regularity.TrialLeibniz
import Regularity.DiracTest

/-!
# A smooth squared radius in the original coordinates, with its exact differential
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


def radSq (a x : Vec) := ∑ i, coordFn a i x ^ 2

theorem radial_smooth (a : Vec) : ContDiff ℝ ∞ (radSq a) :=
  ContDiff.sum fun i _ => (coord_smooth a i).pow 2

theorem rad_nonneg (a x : Vec) : 0 ≤ radSq a x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem rad_below (a x : Vec) : dist x a ^ 2 ≤ radSq a x := by
  have h (i : Fin 4) : ‖(x-a) i‖^2 ≤ radSq a x := by
    rw [Pi.sub_apply,Real.norm_eq_abs,sq_abs]
    exact single_le_sum (f:=fun j => coordFn a j x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have b : ‖x-a‖ ≤ Real.sqrt (radSq a x) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => Real.le_sqrt_of_sq_le (h i)
  rw [dist_eq_norm]
  exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans_eq (Real.sq_sqrt (rad_nonneg _ _))

theorem radial_grad (a x : Vec) (i : Fin 4) :
    fderiv ℝ (radSq a) x (e i) = 2 * coordFn a i x := by
  have b (j : Fin 4) := (contDiff_infty_iff_fderiv.mp (coord_smooth a j)).1 x
  have d (j : Fin 4) : fderiv ℝ (fun y => coordFn a j y ^ 2) x (e i) =
      if i=j then 2 * coordFn a i x else 0 := by
    simp only [sq,fderiv_mul (b j) (b j),ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,coord_grad,smul_eq_mul]
    by_cases h : i = j <;> simp [h,two_mul]
  unfold radSq
  rw [fderiv_sum (A:=fun j y => coordFn a j y ^ 2) (fun j _ => (b j).pow 2),
    ContinuousLinearMap.sum_apply]
  simp only [d,sum_ite_eq,mem_univ,if_true]

theorem radial_comp {f : ℝ → ℝ} {r : ℝ} {a x : Vec} (i : Fin 4)
    (p : HasDerivAt f r (radSq a x)) :
    fderiv ℝ (fun y => f (radSq a y)) x (e i) = r * (2 * coordFn a i x) := by
  have d := p.hasFDerivAt.comp x
    (((contDiff_infty_iff_fderiv.mp (radial_smooth a)).1 x).hasFDerivAt)
  change fderiv ℝ (f ∘ radSq a) x (e i) = _
  rw [d.fderiv,ContinuousLinearMap.comp_apply,radial_grad]
  change (2 * coordFn a i x) • r = _
  rw [smul_eq_mul,mul_comm]

#print axioms XuGap.MagneticGrid.Regularity.radSq
#print axioms XuGap.MagneticGrid.Regularity.radial_smooth
#print axioms XuGap.MagneticGrid.Regularity.rad_nonneg
#print axioms XuGap.MagneticGrid.Regularity.rad_below
#print axioms XuGap.MagneticGrid.Regularity.radial_grad
#print axioms XuGap.MagneticGrid.Regularity.radial_comp

end XuGap.MagneticGrid.Regularity
