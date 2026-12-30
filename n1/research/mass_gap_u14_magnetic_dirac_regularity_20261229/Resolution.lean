import Regularity.CapSlope
import Regularity.Inset

/-!
# Polynomial resolution for two independently centered profiles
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

open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)


open Real
variable {δ : ℝ} {a x y : Vec}

def oscillation (D δ n : ℝ) := (D/δ^2)*(1/n)

def entryError (D Q δ n : ℝ) := oscillation D δ n + 2*1*(14*(Q*n⁻¹))

def resolutionPrice (c D Q : ℝ) := (D+28*|Q|)/min 1 (c/18)

variable {D Q c n : ℝ} {M : ℕ}

theorem resolution_pos (k : 0 < c) (d : 0 < D) (Q : ℝ) :
    0 < resolutionPrice c D Q :=
  div_pos (by positivity) (lt_min zero_lt_one (by positivity))

theorem scale_abs (p : 0 < δ) (m : δ ≤ 1) (d : 0 < D) (h : 0 < n) (Q : ℝ) :
    |entryError D Q δ n| ≤ (D+28*|Q|)/(n*δ^2) := by
  have f : 0 ≤ D/δ^2*(1/n) := by positivity
  unfold entryError oscillation
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg f,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2*1),
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<14),abs_mul,abs_inv,abs_of_pos h]
  rw [le_div_iff₀ (by positivity : 0 < n*δ^2)]
  rw [add_mul,show D / δ^2 * (1/n)*(n*δ^2) = D by field_simp;exact Or.inl (mul_comm _ _),
    show 2*1*(14*(|Q| *n⁻¹))*(n*δ^2) = 28*|Q| *δ^2 by field_simp;ring]
  exact add_le_add_left (mul_le_of_le_one_right (by positivity) (by nlinarith)) _

theorem resolution_pre (p : 0 < δ) (m : δ ≤ 1) (d : 0 < D) (h : 0 < n) (k : 0 < c)
    (u : resolutionPrice c D Q < n * δ^(M+2)) :
    7*Q < n ∧ |entryError D Q δ n| < min 1 (c/18)*δ^M := by
  have t : 0 < min 1 (c/18) := lt_min zero_lt_one (by positivity)
  have b := (div_lt_iff₀ t).mp u
  have j := min_le_left (1:ℝ) (c/18)
  have r := mul_le_of_le_one_right (show 0 ≤ n*δ^(M+2) by positivity) j
  have z := mul_le_of_le_one_right h.le (pow_le_one₀ p.le m (n:=M+2))
  refine ⟨by linarith only [b,r,z,d,le_abs_self Q,abs_nonneg Q],?_⟩
  refine (scale_abs p m d h Q).trans_lt ?_
  rw [div_lt_iff₀ (by positivity)]
  rw [pow_add] at b
  exact b.trans_eq (by ring)

theorem resolution_error (p : 0 < δ) (m : δ ≤ 1) (d : 0 < D) (h : 0 < n) (k : 0 < c)
    (u : resolutionPrice c D Q < n * δ^(M+2)) :
    6*(entryError D Q δ n*(2*1+entryError D Q δ n)) < c*δ^M := by
  have z := (resolution_pre p m d h k u).2
  have a : |entryError D Q δ n| ≤ 1 := z.le.trans
    ((mul_le_of_le_one_right (le_min zero_le_one (by positivity)) (pow_le_one₀ p.le m)).trans
      (min_le_left _ _))
  have b := z.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg p.le _))
  have v : (entryError D Q δ n)^2 ≤ |entryError D Q δ n| := by
    rw [←sq_abs,sq]
    exact mul_le_of_le_one_right (abs_nonneg _) a
  linarith only [le_abs_self (entryError D Q δ n),v,b]

#print axioms XuGap.MagneticGrid.Regularity.oscillation
#print axioms XuGap.MagneticGrid.Regularity.entryError
#print axioms XuGap.MagneticGrid.Regularity.resolutionPrice
#print axioms XuGap.MagneticGrid.Regularity.resolution_pos
#print axioms XuGap.MagneticGrid.Regularity.scale_abs
#print axioms XuGap.MagneticGrid.Regularity.resolution_pre
#print axioms XuGap.MagneticGrid.Regularity.resolution_error

end XuGap.MagneticGrid.Regularity
