import SelectedSector.SpatialSlice

/-! The time profile has unit integral, half-width 1/(u^4(k+2)) and center at one of the four positive times. Space is dilated by u^5. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit
open scoped ContDiff

variable {P : CurrentProfile} {u : ℝ} (T : CurrentTest P)

def CurrentTest.slice (u : ℝ) (k : ℕ) (j : Fin 4) (x : E4) : ℂ :=
  ((u^4*((k:ℝ)+2) * T.time (u^4*((k:ℝ)+2) * (x 0 - pulseTime ((u^4)⁻¹) j)) *
    T.space ((u^5)⁻¹ • spatialPart x) : ℝ) : ℂ)

theorem CurrentTest.smooth (u : ℝ) (k : ℕ) (j : Fin 4) :
    ContDiff ℝ ∞ (T.slice u k j) := by
  have h : ContDiff ℝ ∞ (fun x : E4 => x 0) :=
    (EuclideanSpace.proj 0 : E4 →L[ℝ] ℝ).contDiff
  exact Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul
    (T.temporal.comp (contDiff_const.mul (h.sub contDiff_const)))).mul
      (T.spatial.comp (contDiff_const.smul spatialPart.contDiff)))

theorem CurrentTest.located (hu : 0 < u) (k : ℕ) (j : Fin 4)
    {x : E4} (hx : x ∈ Function.support (T.slice u k j)) :
    (u^4)⁻¹/2 ≤ x 0 ∧ x 0 ≤ 5*(u^4)⁻¹ ∧ ‖spatialPart x‖ ≤ u^5 := by
  have nz := Function.mem_support.mp hx
  simp only [CurrentTest.slice,Ne,Complex.ofReal_eq_zero] at nz
  have s := T.ball _ (right_ne_zero_of_mul nz)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (u^5)⁻¹),
    inv_mul_le_iff₀ (by positivity),mul_one] at s
  have a := T.unit _ (right_ne_zero_of_mul (left_ne_zero_of_mul nz))
  rw [abs_mul,abs_of_pos (by positivity : 0 < u^4*((k:ℝ)+2))] at a
  have b : |x 0 - pulseTime ((u^4)⁻¹) j| ≤ (u^4)⁻¹/2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < u^4*((k:ℝ)+2))
    apply a.trans
    field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith only [show 0 ≤ u^4*(k:ℝ) by positivity]
  obtain ⟨l,r⟩ := abs_le.mp b
  obtain ⟨p,q⟩ := pulseTime_bounds (by positivity : 0 ≤ (u^4)⁻¹) j
  exact ⟨by linarith,by linarith,s⟩

#print axioms XuGap.SelectedSector.CurrentTest.slice
#print axioms XuGap.SelectedSector.CurrentTest.smooth
#print axioms XuGap.SelectedSector.CurrentTest.located
end XuGap.SelectedSector
