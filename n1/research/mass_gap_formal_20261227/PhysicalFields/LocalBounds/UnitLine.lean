import LocalBounds.UnitPoint
import LocalBounds.TimeEndpoint

/-!
# Change of time variable on the entire common domain

All cutoffs are compared. The identification on D uses the two
adjoints in Sector.ext. No invariance under a physical dilation group
is assumed.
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
variable (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    {A : Point s} {Δ C : ℝ} {d : ℕ} (h : pointLow A Δ C) (hd : Δ ≤ d)
    (hr : 1 ≤ r)

theorem Compose.unit_time_change {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] (hp : 0 < r) (f : TimeTest) (U : ℝ → Y) :
    (∫ t : ℝ, f t • U (r*t)) = ∫ t : ℝ, timeDilate f r⁻¹ t • U t := by
  let W := fun t : ℝ => timeDilate f r⁻¹ t • U t
  have step (t : ℝ) : f t • U (r*t) = r • W (r • t) := by
    simp only [W,smul_eq_mul,timeDilate_apply f (inv_pos.mpr hp),inv_mul_cancel_left₀ hp.ne']
    rw [smul_assoc,smul_inv_smul₀ hp.ne']
  simp_rw [step]
  rw [integral_smul,Measure.integral_comp_smul,Module.finrank_self,pow_one,
    abs_of_pos (inv_pos.mpr hp),smul_inv_smul₀ hp.ne']

theorem Compose.unit_line (f : TimeTest) (x : Spacetime) :
    lineOperator (unitGenerators g (zero_lt_one.trans_le hr))
      (unit_positive s (zero_lt_one.trans_le hr) pos) (unitPoint h hd hr) f x =
       (↑(r^Δ) : ℂ) • lineOperator g pos A (timeDilate f r⁻¹) (r • x) := by
  let hp := zero_lt_one.trans_le hr
  apply (unitSector s hp).ext
  intro e he
  rw [line_cut _ _ _ _ he,Sector.scalar,unit_compress,line_cut _ _ _ _ (div_pos he hp)]
  rw [← unit_time_change hp f (fun t => (m.tr (e/r)).orbit (A.block (e/r)) (r • x+t • basis 0)),
    ← integral_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [unit_point_block h hd hr he,unit_orbit,smul_add,smul_smul,Translations.orbit,
    mul_smul_comm,smul_mul_assoc,smul_comm]
  rfl

theorem Compose.unit_dyadic (f : TimeTest) (k j : ℕ) :
    timeDilate (timeDilate f (2^(j+k))) ((2:ℝ)^k)⁻¹ = timeDilate f (2^j) := by
  ext u
  have e : (2:ℝ)^(j+k)*((2:ℝ)^k)⁻¹ = 2^j := by
    rw [pow_add,mul_inv_cancel_right₀ (by positivity : (2:ℝ)^k ≠ 0)]
  rw [timeDilate_apply _ (by positivity),timeDilate_apply _ (by positivity),
    timeDilate_apply _ (by positivity),← mul_assoc,e,smul_smul,mul_comm _ ((2:ℝ)^(j+k)),e]

theorem Compose.unit_site (k j : ℕ) (x : Spacetime) :
    let h₂ : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    siteRead (unitGenerators g (zero_lt_one.trans_le h₂))
      (unit_positive s (zero_lt_one.trans_le h₂) pos) (unitPoint h hd h₂) (j+k) x =
      (↑(((2:ℝ)^k)^Δ) : ℂ) • siteRead g pos A j ((2:ℝ)^k • x) := by
  dsimp only [siteRead]
  rw [unit_line,siteTest,unit_dyadic]
  rfl

#print axioms XuGap.Compose.unit_time_change
#print axioms XuGap.Compose.unit_line
#print axioms XuGap.Compose.unit_dyadic
#print axioms XuGap.Compose.unit_site
end XuGap
