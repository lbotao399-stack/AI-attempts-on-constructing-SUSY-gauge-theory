import StressSamples.Majority
import StressSamples.Scale

/-! The row and the center may use different finite blocks. No good-set oracle enters the rule. -/
noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped ContDiff ComplexConjugate InnerProductSpace
open StressReadings
namespace StressSamples

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {k : ℕ}
structure Schedule where
  size : ℕ → ℕ
  query : ∀ n, Fin (size n + 1) → ℕ

def Stable (k : ℕ) (s : Schedule) (a b : ℕ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∀ᶠ n in atTop, ∃ G : Finset (Fin (s.size n + 1)),
    Major G ∧ ∀ i ∈ G, M ≤ s.query n i ∧
      dist (a (s.query n i)) (b (s.query n i)) ≤ δ * width (s.query n i) ^ (4*k)

def block (s : Schedule) (x : Points k) (a : ℕ → ℂ) (n : ℕ) :=
  trimmed fun i => normalized x a (s.query n i)

theorem norm_dist (x : Points k) (a b : ℕ → ℂ) (m : ℕ) :
    dist (normalized x a m) (normalized x b m) =
      dist (a m) (b m) / (factor ^ k * width m ^ (4*k)) := by
  rw [normalized, normalized, dist_eq_norm, dist_eq_norm, ← sub_div, norm_div,
    Complex.norm_real, Real.norm_of_nonneg (mass_pos x m).le, mass_scale]

theorem block_limit (s : Schedule) {x : Points k} {a b : ℕ → ℂ} {v : ℂ}
    (h : Stable k s a b) (l : Tendsto (normalized x b) atTop (𝓝 v)) :
    Tendsto (block s x a) atTop (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨M,hM⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp l (ε / 8) (by positivity))
  have p := pow_pos factor_pos k
  filter_upwards [h ((ε/8) * factor ^ k) (by positivity) M] with n hn
  obtain ⟨G,hG,good⟩ := hn
  refine lt_of_le_of_lt (trimmed_error (fun i => normalized x a (s.query n i)) v
    (δ := ε/4) hG ?_) (by linarith)
  intro i hi
  obtain ⟨lo,step⟩ := good i hi
  have e : dist (normalized x a (s.query n i)) (normalized x b (s.query n i)) ≤ ε/8 := by
    rw [norm_dist, div_le_iff₀ (mul_pos p (pow_pos (width_pos _) _)), ← mul_assoc]
    exact step
  exact (dist_triangle _ (normalized x b (s.query n i)) v).trans
    (by linarith [hM _ lo])

theorem kernel_limit (s : Schedule) {x : Points k} {a : ℕ → ℂ} {F : Kernel k}
    (hf : DifferentiableOn ℂ F (tube k)) (hx : x ∈ cells k)
    (h : Stable k s a (integralRow F x)) :
    Tendsto (block s x a) atTop (𝓝 (F (euclid x))) :=
  block_limit s h (mean_limit hf hx)

#print axioms StressSamples.Schedule
#print axioms StressSamples.Stable
#print axioms StressSamples.block
#print axioms StressSamples.norm_dist
#print axioms StressSamples.block_limit
#print axioms StressSamples.kernel_limit

end StressSamples
