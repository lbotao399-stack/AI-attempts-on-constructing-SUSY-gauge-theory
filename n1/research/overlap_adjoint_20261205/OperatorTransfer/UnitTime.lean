import XuGap.OddBox
import XuGap.TensorGap
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Time flows for the two external legs
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 800000
set_option maxRecDepth 4600

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {G : H →L[ℂ] H} {v : Spacetime}
local notation "OpH" => H →L[ℂ] H

def flow {A : Spacetime → OpH}
    (h : HasLineDerivAt ℝ A G 0 v) (hg : ‖G‖ ≤ 1)
    (zero : A 0 = 1) (norm : ∀ x, ‖A x‖ ≤ 1)
    (mul : ∀ x y, A (x+y) = A x * A y) :
    BandFlow H 1 where
  U t := A (t • v)
  G := G
  initial := by rw [zero_smul,zero]
  generator := hg
  contract t := norm _
  derivative t := by
    have h0 : HasDerivAt (fun s : ℝ => A (s • v)) G (t-t) := by
      simpa only [sub_self,HasLineDerivAt,zero_add] using h
    have eq : (fun s : ℝ => A (s • v)) =
        fun s : ℝ => A ((s-t) • v) * A (t • v) := by
      ext s
      rw [← mul,← add_smul,sub_add_cancel]
    have k := (h0.comp_sub_const t t).mul_const (A (t • v))
    exact eq.symm ▸ k

theorem split_orbit (T : Translations H) (Y : OpH) (x : Spacetime) (t : ℝ) :
    T.orbit Y (x + t • v) = T.L (t • v) * T.orbit Y x * T.R (t • v) := by
  rw [add_comm x]
  simp only [Translations.orbit,T.mulL,T.mulR,mul_assoc]

theorem column_convergence [CompleteSpace H] (T : Translations H) (x : Spatial → Spacetime)
    (g : Spatial → ℂ) (hg : Integrable g) (hx : Continuous x)
    {Y : OpH} {V : ℕ → OpH} (h : Tendsto V atTop (𝓝 Y)) :
    Tendsto (fun i => ∫ y, g y • T.orbit (V i) (x y)) atTop
      (𝓝 (∫ y, g y • T.orbit Y (x y))) := by
  have int (B : OpH) : Integrable (fun y => g y • T.orbit B (x y)) :=
    spatial_smear_integrable hg ((T.differentiable B).continuous.comp hx) (fun _ => T.bound B _)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (tendsto_const_nhds (x:=∫ y, ‖g y‖)).mul
    (tendsto_iff_norm_sub_tendsto_zero.mp h)
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) ht
  rw [← integral_sub (int _) (int _),← integral_mul_const]
  refine norm_integral_le_of_norm_le (hg.norm.mul_const _) ?_
  filter_upwards with y
  have eq : T.orbit (V i) (x y) - T.orbit Y (x y) = T.orbit (V i-Y) (x y) := by
    simp only [Translations.orbit,mul_sub,sub_mul]
  rw [← smul_sub,eq,norm_smul]
  exact mul_le_mul_of_nonneg_left (T.bound _ _) (norm_nonneg _)

#print axioms XuGap.EnergyUnits.split_orbit
#print axioms XuGap.EnergyUnits.column_convergence
end EnergyUnits
end XuGap
