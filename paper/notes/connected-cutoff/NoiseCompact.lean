import KernelDensity
import Mathlib.Topology.CompactOpen

/-! # A common compact family of noise densities on a fixed coarse lattice -/
set_option maxRecDepth 6000
set_option maxHeartbeats 600000
namespace Paper.Occupied
open YM YM.Lattice YM.Wilson YM.CF
noncomputable section

/-- The three parameters are the signed exponent coefficient, the reciprocal
one-link normalizer, and the predicted gauge field. Their ranges do not
depend on the fine lattice or the choice of kernel. -/
theorem gauge_noise_compact (G : Gauge) (c : Side) (b : ℝ) :
    ∃ K : Set C(Config G c, ℝ), IsCompact K ∧
      ∀ {f : Side} (T : RG.StepData c f) (β : ℝ) (Q : Config G c),
        |β * T.kernel.penalty| ≤ b → ∃ g ∈ K, ∀ V, g V = T.noise β Q V := by
  let H : C((ℝ × ℝ × Config G c) × Config G c, ℝ) :=
    ⟨fun x => ∏ e, x.1.2.1 * Real.exp (x.1.1 * G.price (x.2 e * (x.1.2.2 e)⁻¹)),
      by fun_prop⟩
  let D : Set (ℝ × ℝ × Config G c) :=
    Set.Icc (-b) b ×ˢ (Set.Icc 0 (Real.exp (b * 2)) ×ˢ Set.univ)
  have hd : IsCompact D := isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)
  refine ⟨H.curry '' D, hd.image H.curry.continuous, ?_⟩
  intro f T β Q hb
  have hs : |-β * T.kernel.penalty| ≤ b := by rwa [neg_mul,abs_neg]
  have hz : (T.penaltyZ β G)⁻¹ ≤ Real.exp (b * 2) := by
    simpa only [RG.StepData.penaltyWeight,G.price_one,mul_zero,Real.exp_zero,mul_one] using
      (normalizedPenalty_bounds T hb (gauge_price_bound G) (1 : G.El)).2
  let x := (-β * T.kernel.penalty, (T.penaltyZ β G)⁻¹, Q)
  have hx : x ∈ D := ⟨abs_le.mp hs,⟨(inv_pos.mpr (T.penaltyZ_pos β)).le,hz⟩,Set.mem_univ _⟩
  exact ⟨H.curry x,⟨x,hx,rfl⟩,fun _ => rfl⟩

theorem noise_compact (c : Side) (b : ℝ) :
    ∃ K : Set C(Config SU.group c, ℝ), IsCompact K ∧
      ∀ {f : Side} (T : RG.StepData c f) (β : ℝ) (Q : Config SU.group c),
        |β * T.kernel.penalty| ≤ b → ∃ g ∈ K, ∀ V, g V = T.noise β Q V :=
  gauge_noise_compact SU.group c b

end
end Paper.Occupied
