import LocalBounds.UnitTransfer
import LocalBounds.RayDerivative
import XuGap.Interpolation

/-!
# A fixed low-pass window controls the entire compressed operator

The slopes of the two sides of the compressed orbit are both bounded
by e. Choose the window once, using the actual first moment of the
kernel. This proof does not assume a sharp transfer cutoff.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4700

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
local notation "OpH" => H →L[ℂ] H
open UniformGradient
variable (g : Generators m)

include g in
theorem Compose.band_regular (he : 0 < e) (U : OpH) :
    RegularOrbit ((m.tr e).orbit U) (2*e*‖U‖) where
  bounded := ⟨‖U‖, (m.tr e).bound U⟩
  diff := (m.tr e).differentiable U
  partials x i := by
    have d := (((m.tr e).differentiable U x).hasFDerivAt.hasLineDerivAt _).unique
      (orbit_bracket g he U i x)
    have eq : (fun k => if i = k then (1:ℝ) else 0) = Hook.e i := by
      funext k
      by_cases h : i = k
      · subst k
        simp [Hook.e]
      · simp [Hook.e,Pi.single_apply,h,Ne.symm h]
    rw [eq,d,norm_smul,Complex.norm_I,one_mul]
    have h := g.cone e he i
    have b := (m.tr e).bound U x
    exact (norm_sub_le _ _).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul h b (norm_nonneg _) he.le))
      ((norm_mul_le _ _).trans (mul_le_mul b h (norm_nonneg _) (norm_nonneg _)))).trans_eq
        (by ring))

include g in
theorem Compose.band_error (he : 0 < e) (U : OpH) (hr : 0 < r) :
    ‖U - operatorTest m e (low r hr.ne') U‖ ≤ 4*unitCut.moment*r*(2*e*‖U‖) := by
  have h := high_difference unitCut (by positivity) hr.le (band_regular g he U)
  rw [(m.tr e).origin,← low_read r hr.ne'] at h
  exact h

include g in
theorem Compose.band_absorb :
    ∃ (b : ℝ) (hb : 0 < b), ∀ e : ℝ, ∀ he : 0 < e, ∀ U : OpH,
      ‖U‖ ≤ 2 * ‖operatorTest m e (low (e*b)⁻¹ (inv_ne_zero (mul_pos he hb).ne')) U‖ := by
  let b := 16*unitCut.moment+1
  have hm := unitCut.moment_nonneg
  have hb : 0 < b := by unfold b;positivity
  refine ⟨b,hb,?_⟩
  intro e he U
  have h := band_error g he U (inv_pos.mpr (mul_pos he hb))
  have k : 4*unitCut.moment*(e*b)⁻¹*(2*e*‖U‖) ≤ ‖U‖/2 := by
    calc
      _ = (8*unitCut.moment*‖U‖)/b := by field_simp;ring
      _ ≤ _ := by
        rw [div_le_iff₀ hb]
        unfold b
        nlinarith [norm_nonneg U]
  let V := operatorTest m e (low (e*b)⁻¹ (inv_ne_zero (mul_pos he hb).ne')) U
  have h' : ‖U - V‖ ≤ ‖U‖/2 := h.trans k
  have t := norm_add_le (U-V) V
  rw [sub_add_cancel] at t
  change ‖U‖ ≤ 2 * ‖V‖
  linarith

theorem Compose.low_window {b : ℝ} (hb : 0 < b) (he : 0 < e)
    (k : Momentum) (h : (low (e*b)⁻¹ (inv_ne_zero (mul_pos he hb).ne')).f k ≠ 0) :
    ‖k‖ ≤ e*(2*b) := by
  rw [low_symbol] at h
  by_contra! h'
  apply h
  apply multiplier_outside
  rw [norm_smul,norm_inv,Real.norm_of_nonneg (mul_pos he hb).le,le_inv_mul_iff₀ (mul_pos he hb)]
  linarith

theorem Compose.low_kernel (hr : r ≠ 0) :
    kernelNorm (low r hr) = kernelNorm base := kernel_dilation base _

#print axioms XuGap.Compose.band_regular
#print axioms XuGap.Compose.band_error
#print axioms XuGap.Compose.band_absorb
#print axioms XuGap.Compose.low_window
#print axioms XuGap.Compose.low_kernel
end XuGap
