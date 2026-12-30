import RootFilter
import RootShell

/-!
# A sharp support scale and a four-volume independent energy error
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (coord)
variable [NeZero n] {f g : Site n → ℝ} {x : Site n}
open XuGap.NativeFourier947 (character character_norm character_sum character_symm)
open XuGap.NativeFourierGradient947 (coordinateStep)
open XuGap.NativeFourierParseval947 (transform transform_parseval_inner)
open XuGap.ActualNativeSobolev (freqEnergy freqEnergy_nonneg)
open XuGap.ActualNativeInverseSum (freq_positive)
open XuGap.ActualMagneticSignedPaths (Step)

theorem rootWeight.total (n : ℕ) [NeZero n] (k : ℕ) :
    (∑ l : FlatSite n, (freqEnergy l)⁻¹ * rootFejer (freqEnergy l) k ^ 2) ≤
      (n:ℝ)^4 * (15 / ((2:ℝ)^k)^2) := by
  have p : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  let R : ℝ := n / (2:ℝ)^k
  have a : 0 < R := by unfold R; positivity
  rw [← sum_filter_add_sum_filter_not univ (fun l : FlatSite n => siteRadius l ≤ R)]
  refine le_trans (add_le_add (sum_le_sum (fun l _ => rootWeight.low l k))
    (sum_le_sum (fun l _ => rootWeight.high l k))) ?_
  rw [← mul_sum,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (inside_shell n a) (by positivity))
    (mul_le_mul_of_nonneg_left (rootShell.outside n a) (by positivity))).trans_eq ?_
  unfold R
  field_simp
  ring

theorem rootTrial.bound (h : rootGreen x f) (k : ℕ) :
    rootEnergy (f-rootTrial x k) (f-rootTrial x k) ≤ 15 / ((2:ℝ)^k)^2 := by
  have p : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  apply le_of_mul_le_mul_left _ (pow_pos p 4)
  rw [rootTrial.energy h]
  exact rootWeight.total n k

theorem rootGreen.upper (h : rootGreen x f) : f x ≤ 5 := by
  have p : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have t := rootTrial.energy h 0
  simp only [rootTrial,sub_zero,h.energy,rootFejer,one_pow,mul_one] at t
  rw [←Finset.sum_erase_add _ _ (mem_univ (0:FlatSite n)),energy_center,inv_zero,add_zero] at t
  apply le_of_mul_le_mul_left _ (pow_pos p 4)
  rw [t,mul_comm]
  exact ActualNativeInverseSum.inverse_energy_sum

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootWeight.total
#print axioms XuGap.MagneticGrid.Centered.rootTrial.bound
#print axioms XuGap.MagneticGrid.Centered.rootGreen.upper

/-!
# The price of a finite link correction relative to the exact Poisson minimizer
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (coord)
variable [NeZero n] {f g : Site n → ℝ} {x : Site n}
variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]
variable {D : Matrix τ ι ℝ} {M : Matrix τ τ ℝ}
variable {Q : Matrix (Link n × Fin 3) ι ℝ} {C : Matrix ι ι ℝ}
variable {T : Matrix (Fin 3) ι ℝ} {j : Fin 3} {α : ℝ}

theorem rootTrial.optimal (s : rootTest D Q T x j)
    (p : C.PosSemidef) (a : 0 < α) (b : C * rootHessian D M Q α = 1)
    (h : rootGreen x f) (k : ℕ) {β : ℝ} (u : 0 < β) :
    0 ≤ (rootVariance (rootCorrected T (rootAdjoint j) (rootBonds (rootTrial x k)) Q) C -
         rootVariance (rootCorrected T (rootAdjoint j) (rootBonds f) Q) C) / β ∧
    (rootVariance (rootCorrected T (rootAdjoint j) (rootBonds (rootTrial x k)) Q) C -
         rootVariance (rootCorrected T (rootAdjoint j) (rootBonds f) Q) C) / β ≤
      120 / (α * β * ((2:ℝ)^k)^2) := by
  rw [s.optimal p a b h (rootTrial x k),add_sub_cancel_left]
  constructor
  · exact div_nonneg (mul_nonneg (div_nonneg (rootEnergy.nonneg _) a.le) (by norm_num)) u.le
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (rootTrial.bound h k) a.le) (by norm_num)) u.le).trans_eq ?_
  ring

theorem rootTrial.drop (s : rootTest D Q T x j)
    (p : C.PosSemidef) (a : 0 < α) (b : C * rootHessian D M Q α = 1)
    (hn : 1 < n) (k : ℕ) :
    ((1 - ((n:ℝ)^4)⁻¹)^2 - 120/((2:ℝ)^k)^2) / α ≤
      rootVariance T C - rootVariance (rootCorrected T (rootAdjoint j) (rootBonds (rootTrial x k)) Q) C := by
  obtain ⟨f,h,_⟩ := rootGreen.unique x
  rw [s.identity p a b (rootTrial x k),add_sub_cancel_left,h.gain,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ a.le
  rw [show (120:ℝ) / ((2:ℝ)^k)^2 = 8 * (15/((2:ℝ)^k)^2) by ring]
  linarith only [h.lower hn,rootTrial.bound h k]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootTrial.optimal
#print axioms XuGap.MagneticGrid.Centered.rootTrial.drop
