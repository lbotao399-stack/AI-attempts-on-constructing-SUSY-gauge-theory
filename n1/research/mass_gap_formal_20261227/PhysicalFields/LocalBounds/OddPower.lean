import LocalBounds.LowAbsorb
import LocalBounds.ScaledPairs

/-!
# Single odd fields on the full input-output band

A fixed low-pass window is absorbed in norm on the actual orbit.
Its support is contained in the boosted box for every positive energy
up to one. No information about the zero transfer mode is required.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}

open UniformGradient

include unit mul strong motion in
theorem Compose.odd_power (loc : F.Local g pos t) (ha : F.parity a = true)
    (hn : ‖n‖ = 1) (hj : 0 ≤ j+1) (wt : spinWeight T n j (F.point a)) :
    singlePower (F.point a) (j+1) := by
  obtain ⟨b,hb,bound⟩ := band_absorb g
  obtain ⟨k,hk⟩ := rotate_axis n hn
  obtain ⟨C,hC,box⟩ := odd_boost_box g pos T unit mul strong motion loc ha hn wt
  have hu := kernel_nonneg base
  have hB : 0 < 2*b := by positivity
  refine ⟨2*kernelNorm base*C*(2*b*Real.sqrt (2*b)),hj,by positivity,?_⟩
  intro e he
  let f := low (e*b)⁻¹ (inv_ne_zero (mul_pos he.1 hb).ne')
  let U := (F.point a).block e
  have cov := boost_covers hk hn he (f:=f) (low_window hb he.1)
  have hd := boost_widths_pos he.1 hB
  have test := covered_test m e U hd cov
  rw [show kernelNorm f = kernelNorm base from low_kernel _] at test
  have vol := boost_volume he.1 hB zero_lt_one
  dsimp only at vol
  simp only [mul_one,Real.sqrt_one] at vol
  refine (bound e he.1 U).trans ((mul_le_mul_of_nonneg_left
    (test.trans (mul_le_mul_of_nonneg_left (box e he _ (frame_plane_axes _) _ hd 0) hu))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  rw [vol,packet_real he.1,Real.rpow_add he.1,Real.rpow_one]
  ring

include unit mul strong motion in
theorem Compose.null_power (loc : F.Local g pos t) (ha : F.parity a = true)
    (hn : ‖n‖ = 1) (wt : spinWeight T n (3/2) (F.point a)) :
    singlePower (F.point a) (5/2) := by
  rw [show (5:ℝ)/2 = 3/2+1 by norm_num]
  exact odd_power g pos T unit mul strong motion loc ha hn (by norm_num) wt

#print axioms XuGap.Compose.odd_power
#print axioms XuGap.Compose.null_power
end XuGap
