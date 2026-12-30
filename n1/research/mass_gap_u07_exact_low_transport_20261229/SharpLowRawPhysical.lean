import XuGap.SharpLowRawBand
import XuGap.SharpLowRawError
import XuGap.SharpSeaSelected

/-!
# A raw decoding operator with the actual measurement scalar

The calibration at every root and every fine site is needed on
every history for the fallback cost. The stronger exposure bound
is used only for the good price.
-/

noncomputable section
open LinearMap XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.SharpLow

variable {n k : ℕ} {A : Type} [Fintype A]
    (p : Site k → Site n × A → ℝ)
    (T : Site k → Site n × A → Fibre →ₗᵢ[ℂ] Fibre)
    (b W : ℝ) (F : Fine n →ₗ[ℂ] Fine n) (j : ℕ)

def rawLift := (((wave b W)⁻¹:ℝ) : ℂ) • iterate (retained p T b 1) F j

def rawPath := (iterate (retained p T b 1) F j).comp (retained p T b 1)

theorem measured_scalar (x : Fine n) :
    measured p T b W x = (wave b W : ℂ) • retained p T b 1 x := by
  apply PiLp.ext
  intro i
  simp only [measured,retained,coe_mk,AddHom.coe_mk,PiLp.smul_apply,
    one_mul,Complex.ofReal_mul,smul_smul]

theorem raw_factor (hb : 0 < b) :
    (rawLift p T b W F j).comp (measured p T b W) = rawPath p T b F j := by
  apply LinearMap.ext
  intro x
  have h : (wave b W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (wave_pos W hb).ne'
  rw [comp_apply,measured_scalar,map_smul,rawLift,LinearMap.smul_apply,smul_smul,
    Complex.ofReal_inv,mul_inv_cancel₀ h,one_smul]
  rfl

theorem raw_lift_cap (hb : 0 < b) (ha : Calibrated p b)
    (hf : ∀ x, ‖F x‖ ≤ ‖x‖) (y : Fine k) :
    (Real.exp W / b) * ‖rawLift p T b W F j y‖^2 ≤ j * ‖y‖^2 := by
  have h : ∀ x, ‖retained p T b 1 x‖ ≤ ‖x‖ := by
    intro x
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simpa only [one_pow,one_mul] using column_bound p T b 1 ha.1 ha.2.1 ha.2.2 x
  rw [← wave_sq b W hb,rawLift,LinearMap.smul_apply,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← mul_assoc,← mul_pow,
    mul_inv_cancel₀ (wave_pos W hb).ne',one_pow,one_mul]
  exact iterate_all h hf j y

variable {p b}

theorem Calibrated.contract (ha : Calibrated p b) (x : Fine n) :
    ‖retained p T b 1 x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simpa only [one_pow,one_mul] using column_bound p T b 1 ha.1 ha.2.1 ha.2.2 x

theorem raw_path_cap (ha : Calibrated p b) (hf : ∀ x, ‖F x‖ ≤ ‖x‖) (x : Fine n) :
    ‖rawPath p T b F j x‖^2 ≤ j * ‖x‖^2 :=
  (iterate_all (ha.contract T) hf j _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ha.contract T x) 2)
      (Nat.cast_nonneg _))

variable [NeZero n] {U : Config n} {q r c d : ℝ} {F T}

theorem Exposure.budget (h : Exposure p T b U q c) (ha : Calibrated p b)
    (hf : ∀ x, ‖F x‖ ≤ ‖x‖)
    (hs : ∀ x, ‖hidden (project (basis U) (energy U) q) (F x)‖ ≤ d * ‖x‖)
    (hr : c^2 + 4*d ≤ r^2) : Budget (retained p T b 1) F r := by
  refine stop_band (ha.contract T) hf (c := c) ?_ hs hr
  intro z hz
  have h₁ := (h.gram ha.1 ha.2.1 ha.2.2 (σ := 1) z hz).1
  linarith only [h₁]

theorem Exposure.raw_error (h : Exposure p T b U q c) (ha : Calibrated p b)
    (hf : ∀ x, ‖F x‖ ≤ ‖x‖)
    (hs : ∀ x, ‖hidden (project (basis U) (energy U) q) (F x)‖ ≤ d * ‖x‖)
    (hr : c^2 + 4*d ≤ r^2) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    {δ : ℝ} (hd : 0 ≤ δ) {x : Fine n} (hx : ‖x-F x‖ ≤ δ * ‖x‖) :
    ‖x - rawPath p T b F j x‖ ≤ (r^j + δ/(1-r)) * ‖x‖ :=
  (h.budget ha hf hs hr).error (ha.contract T) hr₀ hr₁ hd hx j

#print axioms XuGap.SharpLow.rawLift
#print axioms XuGap.SharpLow.rawPath
#print axioms XuGap.SharpLow.measured_scalar
#print axioms XuGap.SharpLow.raw_factor
#print axioms XuGap.SharpLow.raw_lift_cap
#print axioms XuGap.SharpLow.Calibrated.contract
#print axioms XuGap.SharpLow.raw_path_cap
#print axioms XuGap.SharpLow.Exposure.budget
#print axioms XuGap.SharpLow.Exposure.raw_error

end XuGap.SharpLow
