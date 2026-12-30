import LossDraw

/-!
# The measured lower bound uses one change at a time on the original density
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

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
attribute [local instance] Choices.finite
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure; infer_instance
variable [NeZero n] [NeZero m]
variable {d : Draw n m} {D : Layer n m} {x : Density n} {r ρ : ℝ}
    {F G : Set (Site n)} {H J : Set (Site m)}
variable (h : ∀ U, spinRows (D.S U)) (z : ∀ U, rowEstimate (D.S U) ρ r)
    (u₀ : coversRegion F H ρ) (v₀ : coversRegion G J ρ) (p : ∀ U, pairCone (x.v U))
def Draw.singles (d : Draw n m) (D : Layer n m) (x : Density n) (r : ℝ)
    (F G : Set (Site n)) (H J : Set (Site m)) (U : Config n) (V : Config m) :=
  ∑ t, d.mass t U V * (oneLoss r (D.S (d.input t (U,V))) F H J (x.v U) +
                     oneLoss r (D.S (d.input t (U,V))) G J H (x.v U))

omit [NeZero n] [NeZero m] in
include z u₀ v₀ p in
theorem Draw.singles_nonneg (d : Draw n m) (U : Config n) (V : Config m) :
    0 ≤ d.singles D x r F G H J U V :=
  sum_nonneg fun _ _ => mul_nonneg (d.mass_pos _ _ _) (add_nonneg
    (oneLoss.nonneg (z _) u₀ (p U) _) (oneLoss.nonneg (z _) v₀ (p U) _))

include h z u₀ v₀ p in
theorem Draw.singles_le (d : Draw n m) (U : Config n) (V : Config m) :
    d.singles D x r F G H J U V ≤ d.discard D x r F G H J U V := by
  rw [d.discard_sum _ h]
  refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (d.mass_pos _ _ _)
  rw [le_sub_iff_add_le',←add_assoc]
  exact (z _).keepSingles u₀ v₀ (p _)

include h z u₀ v₀ p in
theorem Draw.discard_nonneg (d : Draw n m) (U : Config n) (V : Config m) :
    0 ≤ d.discard D x r F G H J U V :=
  (d.singles_nonneg z u₀ v₀ p U V).trans (d.singles_le h z u₀ v₀ p U V)

include h z u₀ v₀ p in
theorem Draw.area_upper (d : Draw n m) (V : Config m) :
    densityAt (d.forward D x) H J V ≤ r^2 * (areaMass x F G * ceiling d.y m) := by
  have t : 0 ≤ ∫ U, d.discard D x r F G H J U V ∂linkMeasure n :=
    integral_nonneg (fun U => d.discard_nonneg h z u₀ v₀ p U V)
  rw [d.discard_held,sub_nonneg] at t
  exact t.trans (mul_le_mul_of_nonneg_left
    (d.P.held d.hy (densityAt.int x F G) (fun U => areaProbe.positive _ _ (p U)) V).2
    (sq_nonneg _))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Draw.singles_nonneg
#print axioms XuGap.MagneticGrid.Centered.Draw.singles_le
#print axioms XuGap.MagneticGrid.Centered.Draw.discard_nonneg
#print axioms XuGap.MagneticGrid.Centered.Draw.area_upper

/-!
# The available lower bound on the two unnormalized gauge integrals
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

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
attribute [local instance] Choices.finite
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure; infer_instance
variable [NeZero n] [NeZero m]
variable {d : Draw n m} {D : Layer n m} {x : Density n} {r ρ : ℝ}
    {F G : Set (Site n)} {H J : Set (Site m)}
variable (h : ∀ U, spinRows (D.S U)) (z : ∀ U, rowEstimate (D.S U) ρ r)
    (u₀ : coversRegion F H ρ) (v₀ : coversRegion G J ρ) (p : ∀ U, pairCone (x.v U))
def Draw.singleIntegral (d : Draw n m) (D : Layer n m) (x : Density n) (r : ℝ)
    (F G : Set (Site n)) (H J : Set (Site m)) :=
  ∫⁻ V, ∫⁻ U, ENNReal.ofReal (d.singles D x r F G H J U V) ∂linkMeasure n ∂linkMeasure m

include h z u₀ v₀ p in
theorem Draw.singleIntegral_le (d : Draw n m) :
    d.singleIntegral D x r F G H J ≤ ENNReal.ofReal (r^2 * areaMass x F G - areaMass (d.forward D x) H J) := by
  have i : Integrable (fun V => ∫ U, d.discard D x r F G H J U V ∂linkMeasure n) (linkMeasure m) := by
    simp_rw [d.discard_held]
    exact ((out_integrable d.bond (densityAt.meas x F G) (densityAt.int x F G)).const_mul _).sub
      (densityAt.int _ _ _)
  have e (V) : 0 ≤ ∫ U, d.discard D x r F G H J U V ∂linkMeasure n :=
    integral_nonneg fun U => d.discard_nonneg h z u₀ v₀ p U V
  rw [←d.discard_total D x r F G H J,ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall e)]
  refine lintegral_mono fun V => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (d.discard_integrable D x r F G H J V)
    (Eventually.of_forall (fun U => d.discard_nonneg h z u₀ v₀ p U V))]
  exact lintegral_mono fun U => ENNReal.ofReal_le_ofReal (d.singles_le h z u₀ v₀ p U V)

include h z u₀ v₀ p in
theorem Draw.area_loss (d : Draw n m) :
    areaMass (d.forward D x) H J + (d.singleIntegral D x r F G H J).toReal ≤ r^2 * areaMass x F G := by
  have t : 0 ≤ ∫ V, ∫ U, d.discard D x r F G H J U V ∂linkMeasure n ∂linkMeasure m :=
    integral_nonneg fun V => integral_nonneg fun U => d.discard_nonneg h z u₀ v₀ p U V
  rw [d.discard_total] at t
  have l := ENNReal.toReal_mono ENNReal.ofReal_ne_top (d.singleIntegral_le h z u₀ v₀ p)
  rw [ENNReal.toReal_ofReal t] at l
  exact le_sub_iff_add_le'.mp l

include h z u₀ v₀ p in
theorem Draw.singleIntegral_finite (d : Draw n m) : d.singleIntegral D x r F G H J ≠ ⊤ :=
  ne_of_lt (lt_of_le_of_lt (d.singleIntegral_le h z u₀ v₀ p) ENNReal.ofReal_lt_top)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Draw.singleIntegral_le
#print axioms XuGap.MagneticGrid.Centered.Draw.area_loss
#print axioms XuGap.MagneticGrid.Centered.Draw.singleIntegral_finite
