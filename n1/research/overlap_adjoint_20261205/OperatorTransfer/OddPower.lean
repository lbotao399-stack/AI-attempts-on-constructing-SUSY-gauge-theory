import SingleBox
import LocalBounds.SpinOdd
import LocalBounds.SpectralMesh
import LocalBounds.CanonicalTranslation

/-!
# Unsmoothed power for one extremal odd field

The joint translation mesh reproduces the entire low block.
Both legs can have any momentum in the band, including zero.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

open Compose SpatialInsertion
attribute [local instance] spinTopology

variable (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)
    (T : SL2 → H ≃ₗᵢ[ℂ] H) (unit : ∀ v, T 1 v = v)
    (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (cov : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {F K u ρ L : ℝ} {n : Spatial}

variable {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {P : PointFamily m Λ} {a : Λ}

open Asymptotics
local notation "lo" => 𝓝[>] (0:ℝ)

include g pos unit mul strong cov in
theorem block_read (he : 0 < e) (A : OpH) :
    operatorTest m e (UniformGradient.low (1/(4*e)) (by positivity)) A = A := by
  obtain ⟨X,ms,η,S,act⟩ := translation_model g pos
  let B := spinBoosts act T unit mul strong cov
  change offsetRead (((m.tr e).orbit A) ∘ coordinates) 0 _ = A
  rw [UniformGradient.low_read,canonical_translation g B act _ he]
  obtain ⟨res⟩ := both_meshes B he
  simpa only [shellRadius,mul_zero,pow_zero] using res.plateau he A

theorem full_support (he : 0 < e) (k : Momentum)
    (hk : (UniformGradient.low (1/(4*e)) (by positivity)).f k ≠ 0) : ‖k‖ ≤ 8*(e*1) := by
  rw [UniformGradient.low_symbol] at hk
  have h : ‖(1/(4*e)) • k‖ < 2 := lt_of_not_ge (fun h => hk (multiplier_outside _ h))
  rw [norm_smul,Real.norm_of_nonneg (by positivity),one_div,inv_mul_eq_div,
    div_lt_iff₀ (by positivity : 0 < 4*e)] at h
  linarith

include unit mul strong cov in
theorem odd_power (loc : P.Local g pos t) (odd : P.parity a = true)
    (l : ℕ) (hn : ‖n‖ = 1) (wt : spinWeight T n ((l:ℝ)+1/2) (P.point a)) :
    (P.point a).block =O[lo] (fun E : ℝ => E^((l:ℝ)+1+1/2)) := by
  refine IsBigO.of_bound (kernelNorm UniformGradient.base * singleCost P a * (8:ℝ)^((3:ℝ)/2)) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with e he
  have h₀ := he.1
  have hc : kernelNorm (UniformGradient.low (1/(4*e)) (by positivity)) ≤
      kernelNorm UniformGradient.base := (kernel_dilation _ _).le
  have a := single g pos T unit mul strong cov loc odd l hn wt _ he zero_lt_one
    (by norm_num : 0 < (8:ℝ)) (full_support h₀) hc
  rw [block_read g pos T unit mul strong cov h₀,Real.sqrt_one,mul_one,mul_one] at a
  rw [Real.norm_of_nonneg (by positivity),Real.rpow_add h₀,← Real.sqrt_eq_rpow,
    ← Nat.cast_succ,Real.rpow_natCast]
  exact a

#print axioms XuGap.EnergyUnits.block_read
#print axioms XuGap.EnergyUnits.full_support
#print axioms XuGap.EnergyUnits.odd_power
end EnergyUnits
end XuGap
