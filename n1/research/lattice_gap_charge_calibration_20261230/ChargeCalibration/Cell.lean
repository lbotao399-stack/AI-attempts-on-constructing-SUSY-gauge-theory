import ChargeCalibration.Panel
import XuGap.OriginalU05ShrinkCell851

namespace ChargeCalibration
open Filter Topology

/-- Data fixed before the period, coupling, sequence or deficit is given. -/
structure Cell where
  k : Costs
  b : Free
  s : ℕ
  z : ℂ
  C : ℝ
  C₀ : ℝ
  ε : ℕ → ℝ
  hz : z ≠ 0
  hC : 0 ≤ C
  hC₀ : 0 ≤ C₀
  tail : Tendsto ε atTop (𝓝 0)

/-- The AP data for one functional. One coefficient a for all levels.
No sign is assumed for a. -/
structure Experiment (d : Cell) (W a m : ℝ) where
  chain : Chain d.k
  raw : ℕ → Readings
  mass : MassTest d.z d.C W m
  ward : ∀ q > d.s, Ward (chain.frame q) (raw q) (chain.dir q) a
  words : ∀ q > d.s, Panel (chain.frame q) (raw q) d.b d.k.L q W d.C₀ (d.ε q)

def Ready (d : Cell) (q₀ : ℕ) : Prop :=
  d.s < q₀ ∧ ∀ q ≥ q₀, d.ε q ≤ threshold d.b / 2

noncomputable def toll (d : Cell) := 2 * d.C₀ / threshold d.b
noncomputable def overhead (d : Cell) (q₀ : ℕ) := d.k.R^q₀ + d.k.R * toll d
noncomputable def error (d : Cell) (W : ℝ) (q : ℕ) :=
  d.ε q + d.C₀ * W / d.k.R^q

theorem cutoff_exists (d : Cell) : ∃ q₀, Ready d q₀ := by
  have h := d.tail.eventually_le_const (half_pos (threshold_pos d.b))
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  exact ⟨max (d.s+1) n, by omega, fun q hq => hn q (by omega)⟩

theorem toll_nonneg (d : Cell) : 0 ≤ toll d :=
  div_nonneg (mul_nonneg (by norm_num) d.hC₀) (threshold_pos d.b).le

theorem overhead_pos (d : Cell) (q₀ : ℕ) : 0 < overhead d q₀ := by
  have hR := zero_lt_one.trans (base_gt d.k)
  exact add_pos_of_pos_of_nonneg (pow_pos hR _) (mul_nonneg hR.le (toll_nonneg d))

variable {d : Cell} {q₀ q : ℕ} {W a m : ℝ}

theorem admitted (hq₀ : Ready d q₀) (h : q₀ ≤ q) (ht : toll d * W ≤ d.k.R^q) :
    error d W q ≤ threshold d.b := by
  have hr := pow_pos (zero_lt_one.trans (base_gt d.k)) q
  rw [toll, div_mul_eq_mul_div, div_le_iff₀ (threshold_pos d.b)] at ht
  have hh : d.C₀ * W / d.k.R^q ≤ threshold d.b / 2 :=
    (div_le_iff₀ hr).mpr (by linarith)
  unfold error
  linarith [hq₀.2 q h]

theorem select_level (hq₀ : Ready d q₀) (hw : 1 ≤ W) :
    ∃ q ≥ q₀, error d W q ≤ threshold d.b ∧ d.k.R^q ≤ overhead d q₀ * W := by
  obtain ⟨q,hq,ht,hr⟩ := XuGap.originalU05AdaptiveLevel851 _ _ _
    (base_gt d.k) hw (toll_nonneg d) q₀
  exact ⟨q, hq, admitted hq₀ hq ht, hr⟩

end ChargeCalibration

#print axioms ChargeCalibration.cutoff_exists
#print axioms ChargeCalibration.toll_nonneg
#print axioms ChargeCalibration.overhead_pos
#print axioms ChargeCalibration.admitted
#print axioms ChargeCalibration.select_level
