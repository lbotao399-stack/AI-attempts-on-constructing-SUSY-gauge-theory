import LocalBounds.ScaleGeometry
import LocalBounds.OddDivided

/-!
# Passage from dyadic units back to every physical length

Write the separation as R*z with R a dyadic length and 1 ≤ z < 2.
The required energy in the new units is u/z. Only a factor 2^Δ is
lost in the estimate.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4700

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
local notation "OpH" => H →L[ℂ] H
variable {u z j Δ K B : ℝ}

theorem Compose.packet_real (hu : 0 < u) (j : ℝ) : ‖packetWeight j u‖ = u^j := by
  rw [packetWeight,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_inv,neg_mul,neg_neg,Real.rpow_def_of_pos hu]

theorem Compose.dyadic_lift (hΔ : 0 ≤ Δ) (hj : 0 ≤ j) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (f : ℝ → ℝ → ℝ)
    (h : ∀ k : ℕ, ∀ z ∈ Ico (1:ℝ) 2, ∀ e ∈ Ioc (0:ℝ) 1,
      ((2:ℝ)^k)^Δ * f (2^k*z) (e/2^k) ≤ K * (‖packetWeight j e‖ * e) * B)
    (hr : 1 ≤ r) (hu : u ∈ Ioc (0:ℝ) 1) :
    r^Δ * f r (u/r) ≤ (2^Δ*K) * (‖packetWeight j u‖ * u) * B := by
  obtain ⟨k,z,hz,rfl⟩ := dyadic_length hr
  have hp := zero_lt_one.trans_le hz.1
  have he := div_pos hu.1 hp
  have hl := div_le_self hu.1.le hz.1
  have b := h k z hz (u/z) ⟨he,hl.trans hu.2⟩
  rw [show u/z/2^k = u/(2^k*z) by field_simp; exact Or.inl (mul_comm _ _)] at b
  rw [Real.mul_rpow (by positivity) hp.le,mul_comm _ (z^Δ),mul_assoc]
  refine (mul_le_mul_of_nonneg_left b (Real.rpow_nonneg hp.le Δ)).trans ?_
  rw [packet_real he,packet_real hu.1,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le hz.2.le hΔ) hk)
    (mul_le_mul (Real.rpow_le_rpow he.le hl hj) hl he.le (Real.rpow_nonneg hu.1.le _))
    (by positivity) (by positivity)) hb

#print axioms XuGap.Compose.packet_real
#print axioms XuGap.Compose.dyadic_lift
end XuGap
