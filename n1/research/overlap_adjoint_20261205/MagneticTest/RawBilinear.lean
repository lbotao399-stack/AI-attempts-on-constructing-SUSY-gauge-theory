import RawReading

/-!
# Bilinear calculation on one integrated vacuum
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory Real
open scoped ContDiff
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} {K : ℕ} {x y : MagCoord}
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

set_option synthInstance.maxHeartbeats 200000
open scoped Classical
variable (b : Micro S)

def rawRead (b : Micro S) : observables b.side →ₗ[ℂ] observables b.side →ₗ[ℂ] ℂ := by
  refine LinearMap.mk₂ ℂ (fun X Y =>
    (∫ U, originalDensity b X Y U ∂linkMeasure b.side) / (b.vac.integral:ℂ)) ?_ ?_ ?_ ?_
  · intro X V Y
    rw [←add_div,←integral_add (original_integrable b X Y) (original_integrable b V Y)]
    simp [originalDensity,inner_add_right,mul_add]
  · intro z X Y
    rw [smul_eq_mul,←mul_div_assoc,←integral_const_mul]
    simp [originalDensity,inner_smul_right,mul_left_comm]
  · intro X Y V
    rw [←add_div,←integral_add (original_integrable b X Y) (original_integrable b X V)]
    simp [originalDensity,inner_add_right,mul_add]
  intro z X Y
  rw [smul_eq_mul,←mul_div_assoc,←integral_const_mul]
  simp [originalDensity,inner_smul_right,mul_left_comm]

theorem raw_integral (X Y : observables b.side) :
    rawRead b X Y = (∫ U, originalDensity b X Y U ∂linkMeasure b.side) / (b.vac.integral:ℂ) := rfl

theorem read_original (f g : MagCoord → ℝ)
    (a : ∀ x, 0 ≤ f x) (d : ∀ x, 0 ≤ g x) :
    rawRead b (rawMass b f) (rawMass b g) = (localRatio b f g:ℂ) := by
  rw [raw_integral,localRatio,Complex.ofReal_div,←integral_complex_ofReal]
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  rw [localDensity,Complex.ofReal_mul,←complex_piece U b.mass f g a d]
  rfl

theorem read_unit (z : 0 < b.vac.integral) :
    rawRead b (rawUnit b.side) (rawUnit b.side) = 1 := by
  rw [raw_integral,div_eq_iff (Complex.ofReal_ne_zero.mpr z.ne'),one_mul,Column.integral,
    ←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with U
  change (twistedGauge b.β U:ℂ)*⟪plusKet b.side,fineKet U⟫_ℂ =
    (↑(twistedGauge b.β U*emptyRead U):ℂ)
  rw [Complex.ofReal_mul,emptyRead]
  obtain ⟨_,p,e⟩ := plus_choice b.side
  obtain ⟨_,q,h⟩ := fine_choice U
  rw [e,h]
  exact congrArg (fun z : ℂ => (twistedGauge b.β U:ℂ)*z)
    (Complex.ext rfl (vacuum_sign p q).2.2)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.raw_integral
#print axioms XuGap.MagneticGrid.read_original
#print axioms XuGap.MagneticGrid.read_unit
