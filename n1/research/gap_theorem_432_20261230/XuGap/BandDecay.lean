import XuGap.LocalSmear

/-!
# Rapid errors after restricting only the external energies

The constants work for every member of the given family of fields,
including a change of energy units with uniform single field bounds.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {D H P : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E : P → EnergyPieces D H} {A B F : P → ℝ → Module.End ℂ D}

def BandDecay (E : P → EnergyPieces D H) (A : P → ℝ → Module.End ℂ D) : Prop :=
  ∀ d : ℕ, ∃ (q : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w n (a : EnergyInput (E w) n)
    (K : ℝ), 1 ≤ K → (n:ℝ) ≤ K → ∀ v,
      K^d * ‖(E w).read n (A w K (a.includeBand v))‖ ≤ C * (1+(n:ℝ))^q * ‖v‖

theorem RapidCost.band (h : RapidCost E A) : BandDecay E A := by
  obtain ⟨q,hq⟩ := h 2
  intro d
  obtain ⟨C,hc,ha⟩ := hq d
  refine ⟨q,2*C,by positivity,?_⟩
  intro w n a K hk _ v
  have hp := zero_lt_one.trans_le hk
  refine (mul_le_mul_of_nonneg_left ((E w).read_bound n _) (pow_nonneg hp.le d)).trans ?_
  rw [mul_left_comm, mul_assoc (2:ℝ) C, mul_assoc (2:ℝ), mul_assoc C]
  exact mul_le_mul_of_nonneg_left ((ha w K hk _).trans
    (mul_le_mul_of_nonneg_left (a.bound q v) hc)) (by norm_num)

theorem BandDecay.add (ha : BandDecay E A) (hb : BandDecay E B) : BandDecay E (A+B) := by
  intro d
  obtain ⟨p,C,hc,ha⟩ := ha d
  obtain ⟨q,F,hf,hb⟩ := hb d
  refine ⟨max p q,C+F,add_nonneg hc hf,?_⟩
  intro w n a K hk hn v
  have hp := zero_lt_one.trans_le hk
  have hu : 1 ≤ 1+(n:ℝ) := by simp
  rw [Pi.add_apply,Pi.add_apply, LinearMap.add_apply,map_add,add_mul,add_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hp.le d)).trans ?_
  rw [mul_add]
  exact add_le_add ((ha w n a K hk hn v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (le_max_left _ _)) hc) (norm_nonneg _)))
    ((hb w n a K hk hn v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (le_max_right _ _)) hf) (norm_nonneg _)))

theorem BandDecay.compare (hb : BandDecay E B) (h : ∀ w n (a : EnergyInput (E w) n)
    (K : ℝ), 1 ≤ K → (n:ℝ) ≤ K → ∀ v,
      ‖(E w).read n (A w K (a.includeBand v))‖ = ‖(E w).read n (B w K (a.includeBand v))‖) :
    BandDecay E A := by
  intro d
  obtain ⟨q,C,hc,hb⟩ := hb d
  refine ⟨q,C,hc,?_⟩
  intro w n a K hk hn v
  rw [h w n a K hk hn v]
  exact hb w n a K hk hn v

theorem BandDecay.restore (h : BandDecay E F) (ha : WindowCost E A F) : BandDecay E A := by
  have hb := ha.error.band.add h
  rwa [sub_add_cancel] at hb

theorem band_decay_zero (E : P → EnergyPieces D H) : BandDecay E 0 :=
  (rapid_zero E).band

theorem band_decay_killed (E : P → EnergyPieces D H)
    (h : ∀ w n (a : EnergyInput (E w) n) (K : ℝ), 1 ≤ K → (n:ℝ) ≤ K → ∀ v,
      (E w).read n (A w K (a.includeBand v)) = 0) : BandDecay E A := by
  apply (band_decay_zero E).compare
  intro w n a K hk hn v
  rw [h w n a K hk hn v]
  simp

theorem BandDecay.localize (h : BandDecay E A) (ha : WindowCost E A F) : BandDecay E F := by
  have hb := ha.error.neg.band.add h
  rwa [neg_sub,sub_add_cancel] at hb

end XuGap
