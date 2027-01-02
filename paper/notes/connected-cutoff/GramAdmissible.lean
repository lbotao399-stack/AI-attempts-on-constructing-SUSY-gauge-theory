import GramWeight
import GramSquare
import GramTrace
import GramTurn

/-! The SU(2) Haar autocorrelation is admissible in the original Wilson
functional. All radius and coupling choices are made before the finite
positivity tests. No flat core or positive lower bound on the cutoff is used. -/
namespace Paper.ConnectedCutoff
open Matrix Complex MeasureTheory
open scoped ContDiff Matrix.Norms.L2Operator ComplexOrder

/-- The sole outstanding trace endpoint is reached by the smooth Cayley curve.
The smooth even pullback descends through t² without differentiating √ at zero. -/
theorem haarGram_cutoff {b : SU2 → ℝ} (hb : IsCutoff b)
    (hs : ∀ g, b g ≠ 0 → size g ≤ 1/2000) : IsCutoff (haarGram b) := by
  obtain ⟨f,_,_,hf,hiff⟩ := haarGram_trace_endpoint hb hs
  obtain ⟨H,hH,hg⟩ := haarGram_smooth_matrix hb
  let u := fun t : ℝ => haarGram b (gramTurn t)
  have hu : ContDiff ℝ ∞ u := by
    have e : u = H ∘ (fun t : ℝ => (gramTurn t).val) := funext fun t => hg (gramTurn t)
    rw [e]
    exact hH.comp gramTurn_smooth
  have ht (t : ℝ) : u t = f (2 * ((1-t^2)/(1+t^2))) := by
    unfold u
    rw [hf,gramTurn_trace]
  have he : Function.Even u := by
    intro t
    rw [ht,ht,neg_sq]
  obtain ⟨h,hh,heq⟩ := gram_square hu he
  exact hiff.mpr (gram_trace_extension hh fun t => (heq t).trans (ht t))

/-- A normalized cutoff fits any positive support budget, in particular
the radius in the fixed RG setting. The same w works at every β ≥ 0. -/
theorem haarGram_admissible {r : ℝ} (hr : 0 < r) :
    let w := haarGram (unitBump (min r (1/1000)))
    IsCutoff w ∧ w 1 = 1 ∧ (∀ g, r < size g → w g = 0) ∧
      (∀ (ι : Type) [Fintype ι] (g : ι → SU2) (v : ι → ℂ),
        0 ≤ ∑ i, ∑ j, star (v i) * v j * (w ((g i)⁻¹ * g j) : ℂ)) ∧
      (∀ β : ℝ, 0 ≤ β → ∀ (ι : Type) [Fintype ι] (g : ι → SU2) (v : ι → ℂ),
        0 ≤ ∑ i, ∑ j, star (v i) * v j *
          ((Real.exp (β/2 * (trace ((g i)⁻¹ * g j).val).re) *
            w ((g i)⁻¹ * g j) : ℝ) : ℂ)) ∧
      ∀ (N : ℕ+) (β : ℝ),
        0 < latticeIntegral (N:=N) β w (fun _ => 1) / massIntegral N ∧
        latticeIntegral (N:=N) β w (fun _ => 1) ≠ 0 ∧
        ∀ O : GaugeField (N*2) → Grassmann N, Tame O →
          Integrable (fun U => wilsonWeight β w U * berezin
            (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) * O U))
            (gaugeMeasure (N*2)) := by
  let δ := min r (1/1000)
  have hd : 0 < δ := lt_min hr (by norm_num)
  have hs : δ ≤ 1/1000 := min_le_right _ _
  obtain ⟨hb,hsmall,hnorm⟩ := unitBump_cutoff hd hs
  intro w
  refine ⟨haarGram_cutoff hb (fun g hg =>
    (hsmall g hg).trans (by linarith)),hnorm,?_,
    fun _ _ => haarGram_positive_type hb.continuous,
    fun _ hβ _ _ => haarGram_wilson hb.continuous hβ,
    fun _ β => gram_lattice β hd hs⟩
  intro g hg
  by_contra hn
  have hδ : δ ≤ r := min_le_left _ _
  linarith [haarGram_small hsmall g hn]

end Paper.ConnectedCutoff
