import LocalBounds.OddDivided

/-!
# Odd box estimate for an arbitrary compact profile at the physical scale

The constant is fixed before the energy and shell width. This version
has no inverse collision multiplier or dependence on a root.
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


theorem Compose.profile_radius (f : CompactTransfer) :
    ∃ C : ℝ, 0 < C ∧ ∀ e ρ : ℝ, 0 < e → 0 < ρ → ∀ k,
      (atScale f e ρ).f k ≠ 0 → ‖k‖ ≤ e*(C*ρ) := by
  obtain ⟨M,hM⟩ := f.compact.isBounded.exists_norm_le
  refine ⟨|M|+1,by positivity,?_⟩
  intro e ρ he hρ k hk
  have h := hM ((ratio e ρ)⁻¹ • k) (subset_closure (s := Function.support f.f) hk)
  rw [norm_smul,norm_inv,Real.norm_of_nonneg (ratio_pos _ _).le,
    inv_mul_le_iff₀ (ratio_pos e ρ),ratio_eq he hρ] at h
  refine h.trans ?_
  rw [mul_left_comm e (|M|+1),mul_comm (|M|+1)]
  exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self M]) (mul_pos he hρ).le

theorem Compose.profile_box (U : ℝ → H →L[ℂ] H) (hn : ‖n‖ = 1)
    (hbox : ∃ M : ℝ, 0 ≤ M ∧ ∀ e ∈ Ioc (0:ℝ) 1, ∀ R, spatialAxes R →
      ∀ d : Fin 3 → ℝ, (∀ i, 0 < d i) → ∀ p,
      ‖boxRead m e (boostPlane n e R) (U e) spatialKernel d p‖ ≤
        ‖packetWeight j e‖ * (M * Real.sqrt (d 0 * d 1 * d 2)))
    (f : CompactTransfer) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      ‖operatorTest m e (atScale f e ρ) (U e)‖ ≤
        K * (‖packetWeight j e‖ * e) * (ρ * Real.sqrt ρ) := by
  obtain ⟨M,hM,h⟩ := hbox
  obtain ⟨C,hC,hf⟩ := profile_radius f
  obtain ⟨k,hk⟩ := rotate_axis n hn
  have hs := kernel_nonneg f
  refine ⟨kernelNorm f * M * (C * Real.sqrt C),by positivity,?_⟩
  intro e he ρ hρ
  have hd := boost_widths_pos he.1 (mul_pos hC hρ)
  have cover := boost_covers hk hn he (f := atScale f e ρ) (hf e ρ he.1 hρ)
  have b := covered_test m e (U e) hd cover
  rw [show kernelNorm (atScale f e ρ) = kernelNorm f from kernel_dilation f _] at b
  refine b.trans ((mul_le_mul_of_nonneg_left (h e he _ (frame_plane_axes _) _ hd 0) hs).trans_eq ?_)
  have vol := boost_volume he.1 hC hρ
  dsimp only at vol
  rw [vol]
  ring

include unit mul strong motion in
theorem Compose.odd_profile (loc : F.Local g pos t) (ha : F.parity a = true)
    (hn : ‖n‖ = 1) {k : ℕ} (wt : spinWeight T n ((k:ℝ)+1/2) (F.point a))
    (f : CompactTransfer) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      ‖operatorTest m e (atScale f e ρ) ((F.point a).block e)‖ ≤
        K * (e^(k+1) * Real.sqrt e) * (ρ * Real.sqrt ρ) := by
  obtain ⟨K,hK,h⟩ := profile_box (F.point a).block hn
    (odd_boost_box g pos T unit mul strong motion loc ha hn wt) f
  refine ⟨K,hK,fun e he ρ hρ => (h e he ρ hρ).trans_eq ?_⟩
  rw [half_packet_norm he.1]
  ring

#print axioms XuGap.Compose.profile_radius
#print axioms XuGap.Compose.profile_box
#print axioms XuGap.Compose.odd_profile
end XuGap
