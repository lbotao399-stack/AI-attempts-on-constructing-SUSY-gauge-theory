import TargetThinRows.Tests

/-! Infer the lower estimate from forward measurements. No estimate of an inverse matrix on the unobserved complement enters. -/

namespace TargetThinRows
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume TargetThinNull TargetThinRank Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {m n ν h : ℕ} {φ ψ : ℕ → ℕ}
variable {U : Fin ν → E} {B b : ℝ}
variable {Ω : Type} {l : Filter Ω} {R : Ω → Fin ν → E}
  {P : Ω → Fin ν → E →L[ℂ] ℂ}

def threshold (ν : ℕ) (B : ℝ) := (((1+B)^ν)⁻¹ / 2) / B

theorem threshold_pos (ν : ℕ) (hb : 1 ≤ B) : 0 < threshold ν B := by
  have := zero_lt_one.trans_le hb
  unfold threshold
  positivity

theorem pull_bound {Q : Fin ν → E →L[ℂ] ℂ} (hb : 0 < B)
    (hp : ∀ i, ‖Q i‖ ≤ B) (h : TargetThinRank.lower (measured U Q) b) :
    TargetThinRank.lower U (b/B) := by
  intro a
  rw [div_mul_eq_mul_div,div_le_iff₀ hb,mul_comm _ B]
  exact (h a).trans (observed_norm _ hb.le hp a)

theorem forward_bound (hb : 1 ≤ B) (h : leading l R P B) :
    ∀ᶠ k in l, TargetThinRank.lower (R k) (threshold ν B) := by
  have hp := zero_lt_one.trans_le hb
  have hs : 0 < ((1+B)^ν)⁻¹ / 2 := by positivity
  filter_upwards [h.1,(leading_loss h).eventually (gt_mem_nhds hs)] with k hk hk'
  apply pull_bound (Q := P k) hp hk.1
  exact retain (front_lower (M := measured (R k) (P k)) hb hk.2) hk'.le

theorem supply (hb : 1 ≤ B) (h : leading l R P B) :
    ∃ Q : Ω → Fin ν → E →L[ℂ] ℂ, ∀ᶠ k in l, triangular (R k) (Q k) (threshold ν B)⁻¹ :=
  duals (threshold_pos ν hb) (forward_bound hb h)

end
end TargetThinRows

#print axioms TargetThinRows.threshold
#print axioms TargetThinRows.threshold_pos
#print axioms TargetThinRows.pull_bound
#print axioms TargetThinRows.forward_bound
#print axioms TargetThinRows.supply
