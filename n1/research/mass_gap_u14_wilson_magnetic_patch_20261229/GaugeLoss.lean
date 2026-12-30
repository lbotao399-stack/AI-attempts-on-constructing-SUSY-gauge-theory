import WilsonPatch.ColdShare
import TopGauge

/-!
# A volume-order gauge loss for displacements of order one lattice spacing
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
variable {S : MagneticScales}
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {b : Micro S} {n M : ℕ} [NeZero n] {p : PatchChoice} {K D B β r t : ℝ}
open Real (exp log)



def gaugeCost (B C : ℝ) := 6*(log (XuGap.ActualFiniteSU2OverlapU01.collar 1) - log capPrice +
    B/2*(C+4)^2)

theorem chart_step (m : 0 < M) (d : 0 ≤ D) :
    (0:ℝ) ≤ (D+4*(M:ℝ)⁻¹*n)*(n:ℝ)⁻¹^2 ∧
    (D+4*(M:ℝ)⁻¹*n)*(n:ℝ)⁻¹^2 ≤ (D+4)/(n:ℝ) := by
  have u : 1 ≤ (M:ℝ) := by exact_mod_cast m
  have v : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.one_le
  have x : (0:ℝ) < n := by linarith
  have y : (M:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ u
  refine ⟨by positivity,?_⟩
  rw [inv_pow,←div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<n^2)).mpr
  rw [sq,←mul_assoc ((D+4)/(n:ℝ)),div_mul_cancel₀ _ x.ne']
  nlinarith only [mul_le_mul_of_nonneg_right y x.le,mul_le_mul_of_nonneg_left v d]

theorem plane_loss (m : 0 < M) (d : 0 ≤ D)
    (r : 0 ≤ β) (g : β ≤ B*(n:ℝ)^2) :
    β/2*((D+4*(M:ℝ)⁻¹*n)*(n:ℝ)⁻¹^2)^2 ≤ B/2*(D+4)^2 := by
  obtain ⟨a,t⟩ := chart_step (n:=n) m d
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a t 2)
    (show 0 ≤ β/2 by positivity)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right g
    (show (0:ℝ) ≤ 2 by norm_num)) (sq_nonneg _)) ?_
  have x : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  apply le_of_eq
  field_simp
  ring

theorem gauge_loss (m : 0 < M) (d : 0 ≤ D) (r : 0 ≤ β) (g : β ≤ B*(n:ℝ)^2) :
    log (baseline β n) - (n:ℝ)^4*gaugeCost B D ≤
      log (gaugeFloor n β (D+4*(M:ℝ)⁻¹*n)) := by
  have u := XuGap.ActualU2GaugeMass.collar_identity_positive
  rw [baseline,level,gaugeFloor,gaugeCost,Real.log_pow,Real.log_pow,
    Real.log_mul (Real.exp_pos β).ne' u.ne',Real.log_mul (Real.exp_pos _).ne' cap_positive.ne',
    Real.log_exp,Real.log_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (plane_loss m d r g)
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 4)]

#print axioms XuGap.MagneticGrid.WilsonPatch.gaugeCost
#print axioms XuGap.MagneticGrid.WilsonPatch.chart_step
#print axioms XuGap.MagneticGrid.WilsonPatch.plane_loss
#print axioms XuGap.MagneticGrid.WilsonPatch.gauge_loss

end XuGap.MagneticGrid.WilsonPatch
