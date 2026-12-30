import OrderedMass.Cutoff

/-! A positive lower bound for the compensated vacuum on the original real mass endpoint. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N : ℕ}
variable {z y : ℕ → ℕ → Label → Test → ℂ} {w : Word} {d K : ℝ}
open LatticeDag.Ordered
variable {R' : Renormalization tr} {z' : Subtraction} {𝓥 : Finset Label}
variable {k r r' : ℕ} {δ M η : ℝ}
variable {φ : ℂ → ℂ} {a b : ℝ} {S : Word → Prop}

theorem vacuum_floor (h : vacuumInput tr i N φ b) (hb : b ≤ 1/2) :
    1/2 ≤ ‖weighted (multiplier tr i N φ) (vacuumPath tr i N) 1‖ := by
  let q := vacuumPath tr i N
  let χ := multiplier tr i N φ
  have hχ : DiffContOnCl ℂ χ (Metric.ball 0 2) := discount_regular _ h.1
  have hq : DiffContOnCl ℂ q (Metric.ball 0 2) := empty_regular _ _ _
  have h₀ : χ 0 * q 0 = 1 := multiplier_center (vacuum_reference _ _ _) φ
  have hreg := change_regular hχ hq
  have hm := angular_le (by norm_num) (on_boundary hreg) (h.2.bound hreg)
  have he := (Cap.slope (⟨hreg,hm⟩ : Cap 2 b (change χ q))) le_rfl
  simp only [change, h₀, sub_self, sub_zero] at he
  change 1 / 2 ≤ ‖χ 1 * q 1‖
  have hn := norm_sub_norm_le (1:ℂ) (χ 1 * q 1)
  rw [norm_sub_rev, norm_one] at hn
  linarith

theorem divide_original {p q χ : ℂ} (h : 1 / 2 ≤ ‖χ * q‖) (ha : ‖χ * p‖ ≤ a) :
    ‖p / q‖ ≤ 2*a := by
  have hp : χ * q ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h)
  have hc := (mul_ne_zero_iff.mp hp).1
  have ha' := (norm_nonneg _).trans ha
  rw [← mul_div_mul_left p q hc, norm_div, div_le_iff₀ (norm_pos_iff.mpr hp)]
  nlinarith

theorem difference_ratio {A : ℂ → Config (tr.size i N) → Obs (tr.size i N)}
    (h : vacuumInput tr i N φ b) (hb : b ≤ 1/2) (hA : A ∈ mix _ 2)
    (ht : TaylorBudget a (weighted (multiplier tr i N φ) (amplitude (tr.β i N) (tr.m i N) A))) :
    ‖expect (tr.β i N) (tr.m i N) (A 1)‖ ≤ 2*a := by
  have he := normalized_real (tr.β i N) (tr.m i N) hA 1
  rw [Complex.ofReal_one, one_mul] at he
  rw [← he]
  refine divide_original (vacuum_floor h hb) ?_
  have hχ : DiffContOnCl ℂ (multiplier tr i N φ) (Metric.ball 0 2) := discount_regular _ h.1
  exact ht.interior (weighted_regular hχ (amplitude_regular _ _ hA)) 1 (by norm_num)

#print axioms OrderedMass.vacuum_floor
#print axioms OrderedMass.divide_original
#print axioms OrderedMass.difference_ratio

end OrderedMass
end
