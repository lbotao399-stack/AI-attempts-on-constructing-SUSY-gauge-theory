import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Convergence of data at neighboring couplings

The two endpoints may depend on the cutoff. Apply the real mean
value theorem separately to each function. The intermediate points
need not coincide. Only derivatives of the bare couplings have to
form a normal family.
-/

noncomputable section
open Set Filter Topology
namespace SectorGap.EnergyGrid

def chord (f : ℂ → ℂ) (x y : ℝ) := ((f y).re - (f x).re) / (y-x)

variable {R l r x : ℝ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {u v : ℕ → ℝ}

theorem moving (h : TendstoLocallyUniformlyOn F f atTop (Metric.ball 0 R))
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hx : (x:ℂ) ∈ Metric.ball (0:ℂ) R) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun j => (F j (u j)).re) atTop (𝓝 (f x).re) := by
  have t : Tendsto (fun j => (u j : ℂ)) atTop (𝓝 (x : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hu
  exact (Complex.continuous_re.tendsto _).comp (h.tendsto_comp (hf.continuousOn _ hx) hx
    (tendsto_nhdsWithin_iff.2 ⟨t,t.eventually (Metric.isOpen_ball.mem_nhds hx)⟩))

theorem chords (domain : ∀ z ∈ Icc l r, (z:ℂ) ∈ Metric.ball (0:ℂ) R)
    (hF : ∀ j, DifferentiableOn ℂ (F j) (Metric.ball 0 R))
    (h : TendstoLocallyUniformlyOn (fun j => deriv (F j)) f atTop (Metric.ball 0 R))
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hx : x ∈ Icc l r)
    (b : ∀ j, l ≤ u j ∧ u j < v j ∧ v j ≤ r)
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun j => chord (F j) (u j) (v j)) atTop (𝓝 (f x).re) := by
  have hit (j : ℕ) : ∃ t ∈ Ioo (u j) (v j), (deriv (F j) t).re = chord (F j) (u j) (v j) := by
    have d (t : ℝ) (ht : t ∈ Icc (u j) (v j)) :
        HasDerivAt (fun z : ℝ => (F j z).re) (deriv (F j) t).re t :=
      ((hF j).differentiableAt (Metric.isOpen_ball.mem_nhds
        (domain t ⟨(b j).1.trans ht.1,ht.2.trans (b j).2.2⟩))).hasDerivAt.real_of_complex
    exact exists_hasDerivAt_eq_slope (fun z : ℝ => (F j z).re)
      (fun z : ℝ => (deriv (F j) z).re) (b j).2.1
      (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      (fun t ht => d t (Ioo_subset_Icc_self ht))
  choose t ht he using hit
  have T := tendsto_of_tendsto_of_tendsto_of_le_of_le hu hv
    (fun j => (ht j).1.le) (fun j => (ht j).2.le)
  exact (moving h hf (domain x hx) T).congr he

end SectorGap.EnergyGrid
#print axioms SectorGap.EnergyGrid.moving
#print axioms SectorGap.EnergyGrid.chords
