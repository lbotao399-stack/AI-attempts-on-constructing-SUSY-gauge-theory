import LatticeDag.Split.Charges.MatrixFlow
import SectorGap.Slow

/-!
# Exponential grid for finite dilation systems

The step up to the recurrence is adapted from LatticeDag.Flow.no_log
(Claude, Hope7Happiness, pinned MatrixFlow.lean). Only the unweighted
component must converge. A geometric envelope on its tail suffices.
-/

noncomputable section
open Filter Topology Polynomial LatticeDag.Flow

namespace SectorGap.Probe

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

def radius (m : ℕ) := Real.exp (-(m : ℝ))

theorem positive (m : ℕ) : 0 < radius m := Real.exp_pos _

theorem towards : Tendsto radius atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2
    ⟨Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop),
      Eventually.of_forall positive⟩

theorem no_slow [FiniteDimensional ℂ V] (M : V →L[ℂ] V) (ℓ : V →L[ℂ] ℂ) {F E : ℝ → V} {γ C : ℝ} (γ0 : 0 < γ)
    (hE : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖E r‖ ≤ C * r ^ γ) (hF : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt F ((r⁻¹ : ℝ) • (M (F r) + E r)) r)
    (h : Slow fun m => ℓ (F (radius m))) : False := by
  haveI := FiniteDimensional.complete ℂ V
  obtain ⟨R, R0, hR⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hE.and hF)
  have R0 : (0 : ℝ) < R := R0
  obtain ⟨N, hN⟩ := exists_nat_gt (max (-Real.log R) 0)
  have N0 : (0 : ℝ) < N := (le_max_right _ _).trans_lt hN
  have inR {s : ℝ} (hs : s ≤ -N) : Real.exp s ∈ Set.Ioo 0 R := ⟨Real.exp_pos _, by
    rw [← Real.exp_log R0]; exact Real.exp_lt_exp.2 (by linarith [le_max_left (-Real.log R) 0])⟩
  have C0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hR (inR le_rfl)).1
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  let G (s : ℝ) : V := F (Real.exp s)
  have hG (s : ℝ) (hs : s ≤ -N) : HasDerivAt G (M (G s) + E (Real.exp s)) s := by
    have := (hR (inR hs)).2.scomp s (Real.hasDerivAt_exp s)
    refine this.congr_deriv ?_
    rw [smul_smul, mul_inv_cancel₀ (Real.exp_pos s).ne', one_smul]
  have bE (s : ℝ) (hs : s ≤ -N) : ‖E (Real.exp s)‖ ≤ C * Real.exp (γ * s) := by
    have := (hR (inR hs)).1
    rwa [← Real.exp_mul, mul_comm s γ] at this
  obtain ⟨A, K, K0, stp⟩ := exists_step M
  -- the points `e^{-(N+m)}`
  let p (m : ℕ) : ℝ := -(N + m)
  have pN (m : ℕ) : p m ≤ -N := by simp only [p]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have rec : Small fun m => G (p (m + 1)) - A (G (p m)) := by
    refine ⟨K * C, Real.exp (-γ), Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith), fun m => ?_⟩
    have := stp G (fun s => E (Real.exp s)) (p m) (C * Real.exp (γ * p m)) (fun s hs => hG s (hs.trans (pN m)))
      (fun s hs => (bE s (hs.trans (pN m))).trans (by gcongr))
    have e : p (m + 1) = p m - 1 := by simp only [p]; push_cast; ring
    beta_reduce
    rw [e]
    refine this.trans ?_
    rw [← Real.exp_nat_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg K0 C0)
    simp only [p]
    nlinarith [mul_pos γ0 N0]
  have idm (m : ℕ) : F (radius (m + N)) = G (p m) := by
    simp only [radius, Nat.cast_add, add_comm (m : ℝ) (N : ℝ), G, p]
  have t0 : Tendsto (fun m => ℓ (G (p m))) atTop (𝓝 0) := by
    simpa only [idm] using (tendsto_add_atTop_iff_nat N).mpr h.1
  obtain ⟨L, σ, s0, s1, hs⟩ := small_component A ℓ rec t0
  exact h.tail N L σ s0 s1 fun m => by rw [idm]; exact hs m

end SectorGap.Probe

#print axioms SectorGap.Probe.positive
#print axioms SectorGap.Probe.towards
#print axioms SectorGap.Probe.no_slow
