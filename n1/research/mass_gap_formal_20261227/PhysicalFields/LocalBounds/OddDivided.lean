import LocalBounds.BoostWidths

/-!
# Uniform odd-field estimate for the actual divided profiles

The spatial plane, compact profile and constant stay fixed when e and
ρ vary. Both sides of the point block are projected to energy e.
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
variable {w : Momentum} {e ρ : ℝ}

theorem Compose.kernel_nonneg (f : CompactTransfer) : 0 ≤ kernelNorm f :=
  integral_nonneg fun _ => norm_nonneg _

theorem Compose.half_packet_norm (he : 0 < e) (k : ℕ) :
    ‖packetWeight ((k:ℝ)+1/2) e‖ = e^k * Real.sqrt e := by
  rw [packetWeight,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_inv,neg_mul,neg_neg,← Real.rpow_def_of_pos he,Real.rpow_add he,
    Real.rpow_natCast,Real.sqrt_eq_rpow]

include unit mul strong motion in
theorem Compose.odd_divided (loc : F.Local g pos t) (ha : F.parity a = true)
    (hn : ‖n‖ = 1) (wt : spinWeight T n j (F.point a))
    (hv : v ≠ 0) (hw : ‖w‖ ≤ 1) (f : CompactTransfer) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      ‖operatorTest m e (undo hv w (atScale f e ρ)) ((F.point a).block e)‖ ≤
        K * (‖packetWeight j e‖ * e) * (ρ * Real.sqrt ρ) := by
  obtain ⟨R,C,hR,hC,hf⟩ := divided_boxes hv hw f hn
  obtain ⟨M,hM,h⟩ := odd_boost_box g pos T unit mul strong motion loc ha hn wt
  have hk := kernel_nonneg f
  have hu := kernel_nonneg (rootMultiplier hv w)
  refine ⟨kernelNorm f * kernelNorm (rootMultiplier hv w) * M * (C * Real.sqrt C),
    by positivity,?_⟩
  intro e he ρ hρ
  have hd := boost_widths_pos he.1 (mul_pos hC hρ)
  refine (covered_test m e _ hd (hf e he ρ hρ)).trans ?_
  refine (mul_le_mul (undo_cost hv hw f e ρ) (h e he R hR _ hd 0)
    (norm_nonneg _) (mul_nonneg hk hu)).trans_eq ?_
  have vol := boost_volume he.1 hC hρ
  dsimp only at vol
  rw [vol]
  ring

include unit mul strong motion in
theorem Compose.odd_half_divided (loc : F.Local g pos t) (ha : F.parity a = true)
    (hn : ‖n‖ = 1) {k : ℕ} (wt : spinWeight T n ((k:ℝ)+1/2) (F.point a))
    (hv : v ≠ 0) (hw : ‖w‖ ≤ 1) (f : CompactTransfer) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      ‖operatorTest m e (undo hv w (atScale f e ρ)) ((F.point a).block e)‖ ≤
        K * (e^(k+1) * Real.sqrt e) * (ρ * Real.sqrt ρ) := by
  obtain ⟨K,hK,h⟩ := odd_divided g pos T unit mul strong motion loc ha hn wt hv hw f
  refine ⟨K,hK,fun e he ρ hρ => (h e he ρ hρ).trans_eq ?_⟩
  rw [half_packet_norm he.1]
  ring

include unit mul strong motion in
theorem Compose.high_divided (loc : F.Local g pos t) (ha : F.parity a = true)
    (hn : ‖n‖ = 1) {k : ℕ} (hk : 1 ≤ k)
    (wt : spinWeight T n ((k:ℝ)+1/2) (F.point a))
    (hv : v ≠ 0) (p : Probe L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      ‖operatorTest m e (inverseAt hv p ρ e) ((F.point a).block e)‖ ≤
        K * (e^2 * Real.sqrt e) * (ρ * Real.sqrt ρ) := by
  obtain ⟨K,hK,h⟩ := odd_half_divided g pos T unit mul strong motion loc ha hn wt
    hv p.unit.le p.test
  refine ⟨K,hK,fun e he ρ hρ => (h e he ρ hρ).trans ?_⟩
  have ep := he.1
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one he.1.le he.2 (by omega : 2 ≤ k+1))
      (Real.sqrt_nonneg _)) hK) (by positivity)

#print axioms XuGap.Compose.kernel_nonneg
#print axioms XuGap.Compose.half_packet_norm
#print axioms XuGap.Compose.odd_divided
#print axioms XuGap.Compose.odd_half_divided
#print axioms XuGap.Compose.high_divided
end XuGap
