import XuGap.BoostPatch
import XuGap.OddBox

/-!
# Xu §6 and C.2. Odd fields of arbitrary real boost weight

Only external contractions and covariance in the chosen frame
connect the two momentum bands. The time and space smears on the
boosted band are the ones used in the anticommutator estimate.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {E τ s j : ℝ}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R K : ℝ} {A : Momentum → H →L[ℂ] H}

structure OddFrame (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : ℝ) where
  D : Spatial → H →L[ℂ] H
  cont : Continuous D
  bound : ℝ
  bounded : ∀ y, ‖D y‖ ≤ bound
  radius : ℝ
  M : ℝ
  N : ℝ
  smear : OddBand H radius M N
  P : H →L[ℂ] H
  contract : ‖P‖ ≤ 1
  u : BandFlow H 1
  v : BandFlow H 1
  f : ContDiffBump (0 : ℝ)
  short : 4*1*f.rOut ≤ 1
  cov : ∀ y, P * smear.A y = ∫ t, f.normed volume t • (u.U t * D y * v.U t)
  constant : 2 * oddConstant radius M N spatialKernel ≤ K

structure OddBoost (E j K : ℝ) (A : Momentum → H →L[ℂ] H) where
  frame : OddFrame H K
  push : Momentum → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)
  contract : ∀ x, ‖push x‖ ≤ 1
  mixed : Momentum → Spatial → H →L[ℂ] H
  base : ∀ x, mixed x 0 = A x
  orbit : BoostOrbit E mixed
  cov : ∀ x y, mixed x y =
    (↑((Real.exp (Real.log (1/E)*j))⁻¹) : ℂ) • push x (frame.D y)

theorem OddFrame.box (a : OddFrame H K) {b : Fin 3 → ℝ} (hb : ∀ i, 0 < b i) :
    ‖∫ y, boxKernel spatialKernel b 0 y • a.D y‖ ≤ K * √(b 0*b 1*b 2) :=
  (a.smear.remove a.cont a.bounded a.P a.contract a.u a.v a.f a.short a.cov
    spatialKernel hb 0).trans (mul_le_mul_of_nonneg_right a.constant (Real.sqrt_nonneg _))

theorem OddBoost.box (a : OddBoost E j K A) (he : 0 < E)
    {b : Fin 3 → ℝ} (hb : ∀ i, 0 < b i) (x : Momentum) :
    ‖∫ y, boxKernel spatialKernel b 0 y • a.mixed x y‖ ≤
      E^j * (K * √(b 0*b 1*b 2)) := by
  have hi := spatial_smear_integrable (boxKernel_integrable spatialKernel hb 0).1
    a.frame.cont a.frame.bounded
  simp_rw [a.cov,boost_weight he,smul_comm _ (↑(E^j) : ℂ)]
  rw [integral_smul]
  simp_rw [← map_smul]
  rw [(a.push x).integral_comp_comm hi, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ E^j)]
  refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    (by positivity)
  exact (mul_le_of_le_one_left (norm_nonneg _) (a.contract x)).trans (a.frame.box hb)

def oddPatchCost (g : 𝓢(Momentum, ℂ)) (K R : ℝ) :=
  shellCost g * K * R^((3:ℝ)/2)

theorem OddBoost.bound (a : OddBoost E j K A)
    (he : 0 < E) (he' : E ≤ 1) (ht : 0 < τ) (hr : 0 < R)
    {g : 𝓢(Momentum, ℂ)} (hs : ∀ k, g k ≠ 0 → ‖k‖ ≤ R) :
    ‖shellRead g τ A‖ ≤ oddPatchCost g K R * E^(j+1) * (τ/E)^((3:ℝ)/2) := by
  have h : (fun x => a.mixed x 0) = A := funext a.base
  have e := a.orbit.insert he he' ht hr hs
  rw [h] at e
  rw [e]
  refine (shellRead_norm g τ (a.box he (boost_widths_pos he (mul_pos hr ht)))).trans_eq ?_
  rw [mul_left_comm (E^j) K,boost_volume he (mul_pos hr ht),mul_div_assoc,
    Real.mul_rpow hr.le (div_pos ht he).le]
  unfold oddPatchCost
  ring

end XuGap
