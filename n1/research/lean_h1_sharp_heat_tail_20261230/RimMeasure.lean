import RimBand
import RimLower
import RimWidth
import RimLocate

/-!
# Prescribe the speed on a full interval by a single probability measure
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.SlowEdge
variable {T : Theory}

theorem slow (e : ℝ) {h : ℝ} (hh : 0 < h)
    {r : ℕ → ℝ → ℝ} (hr : ∀ k, Tendsto (r k) atTop (𝓝 0)) :
    ∃ ν : Measure ℝ, ν univ = 1 ∧
      (∀ s : Set ℝ, MeasurableSet s → (ν s = 0 ↔ volume (s ∩ Ioc e (e+h)) = 0)) ∧
      ∀ k : ℕ, ∀ c : ℝ, ∀ᶠ t in atTop, c * |r k t| < read ν e t := by
  obtain ⟨A,a,b⟩ := schedule hr
  have p (n : ℕ) : 0 < A n := lt_of_lt_of_le (by positivity) (a n)
  obtain ⟨s,l,d⟩ := sizes hh p
  let ν := mix e (width h A)
  have z : ∀ q : Set ℝ, MeasurableSet q → (ν q = 0 ↔ volume (q ∩ Ioc e (e+h)) = 0) :=
    fun _ m => support m l d
  have c : ∀ᵐ u ∂ν, e < u := (band_ae z).mono fun _ x => x.1
  refine ⟨ν,mix_total e s,z,dominate a b ?_⟩
  intro n t ht hn
  exact lower s ht c (n+1) (small p n ht hn)

#print axioms GoT.SlowEdge.slow
end GoT.SlowEdge
