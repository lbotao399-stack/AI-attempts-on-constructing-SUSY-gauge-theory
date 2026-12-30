import StressSamples.Blocks

/-! Raw small errors, a single observation or moving blocks with only one extra honest vote. -/
noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped ContDiff ComplexConjugate InnerProductSpace
open StressReadings
namespace StressSamples

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {k : ℕ}
/-- An unscaled bound, in the same units as the source data. -/
def Precise (k : ℕ) (a b : ℕ → ℂ) : Prop :=
  Tendsto (fun m => dist (a m) (b m) / width m ^ (4*k)) atTop (𝓝 0)

theorem precise_iff (a b : ℕ → ℂ) :
    Precise k a b ↔ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ m in atTop, dist (a m) (b m) ≤ δ * width m ^ (4*k) := by
  constructor
  · intro h δ hd
    filter_upwards [h.eventually (gt_mem_nhds hd)] with m hm
    exact (div_lt_iff₀ (pow_pos (width_pos m) _)).mp hm |>.le
  · intro h
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [h _ (half_pos he)] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg dist_nonneg (pow_pos (width_pos _) _).le)]
    exact ((div_le_iff₀ (pow_pos (width_pos m) _)).mpr hm).trans_lt (half_lt_self he)

def single : Schedule := ⟨fun _ => 0, fun n _ => n⟩

theorem single_iff (a b : ℕ → ℂ) : Stable k single a b ↔ Precise k a b := by
  rw [precise_iff]
  constructor
  · intro h δ hd
    filter_upwards [h δ hd 0] with n hn
    obtain ⟨G,hm,hG⟩ := hn
    obtain ⟨i,hi⟩ := major_ne hm
    exact (hG i hi).2
  · intro h δ hd M
    filter_upwards [eventually_ge_atTop M,h δ hd] with n hn he
    exact ⟨Finset.univ,full_major,fun _ _ => ⟨hn,he⟩⟩

def moving : Schedule := ⟨fun n => 2*n, fun n i => n + i.val⟩

/-- The block is the full interval from n through 3n. The good positions may change with n. -/
theorem moving_stable {a b : ℕ → ℂ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∃ G : Finset (Fin (2*n + 1)),
      n < G.card ∧ ∀ i ∈ G, dist (a (n+i.val)) (b (n+i.val)) ≤ δ * width (n+i.val) ^ (4*k)) :
    Stable k moving a b := by
  intro δ hd M
  filter_upwards [h δ hd,eventually_ge_atTop M] with n hn hm
  obtain ⟨G,hG,hg⟩ := hn
  refine ⟨G,?_,fun i hi => ⟨hm.trans (Nat.le_add_right n i.val),hg i hi⟩⟩
  change Major G
  rw [Major,Fintype.card_fin]
  omega

theorem precise_self (k : ℕ) (b : ℕ → ℂ) : Precise k b b := by
  simp [Precise]

theorem precise_of_eventual {a b : ℕ → ℂ} (h : a =ᶠ[atTop] b) :
    Precise k a b := by
  apply (precise_self k b).congr'
  filter_upwards [h] with m hm
  simp only [hm]

#print axioms StressSamples.Precise
#print axioms StressSamples.precise_iff
#print axioms StressSamples.single
#print axioms StressSamples.single_iff
#print axioms StressSamples.moving
#print axioms StressSamples.moving_stable
#print axioms StressSamples.precise_self
#print axioms StressSamples.precise_of_eventual

end StressSamples
