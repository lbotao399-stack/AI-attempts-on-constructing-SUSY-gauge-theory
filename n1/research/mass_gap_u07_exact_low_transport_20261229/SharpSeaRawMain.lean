import XuGap.SharpLowRawField
import XuGap.SharpSeaRawMean

/-!
# One finite procedure on every actual sea history

The proof uses spectral projections to state and bound the error.
The substitute itself uses only the original retained array, its
adjoint, and the chosen contraction. There is no decision based on
the spectrum or on the exceptional set in that expression.
-/

noncomputable section
open MeasureTheory XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
open XuGap.Measured.Sea XuGap.OriginalMeasure
namespace XuGap.SharpLow

variable {n k : ℕ} [NeZero n] {I Ω A : Type} [MeasurableSpace Ω] [Fintype A]
    (S : Experiment n I Ω)
    (p : Ω → Site k → Site n × A → ℝ)
    (T : Ω → Site k → Site n × A → Fibre →ₗᵢ[ℂ] Fibre)
    (b : ℝ) (W : Ω → ℝ) (F : Ω → Fine n →ₗ[ℂ] Fine n) (j : ℕ)
    {r d L R δ : ℝ}

theorem iterative_transport
    (hp : ∀ t a, Measurable fun ω => p ω t a)
    (ht : ∀ t a x i, Measurable fun ω => T ω t a x i)
    (hw : Measurable W) (hf : Borel F) (hb : 0 < b)
    (ha : ∀ ω, Calibrated (p ω) b) (hm : ∀ ω x, ‖F ω x‖ ≤ ‖x‖)
    (hr : 0 < r) (hr' : r < 1) (hd : 0 < d) (hδ : 0 ≤ δ)
    (hl : 0 ≤ L) (hk : 1 ≤ (1-r^2)*L^2)
    (G : Set Ω) (hg : MeasurableSet G)
    (hx : ∀ ω ∉ G, gaugeDensity S.β (S.D.link ω) ≠ 0 →
      Budget (retained (p ω) (T ω) b 1) (F ω) r ∧
      ∀ x, Low (basis (S.D.link ω)) (energy (S.D.link ω)) (d^2) x →
        ‖x-F ω x‖ ≤ δ * ‖x‖)
    (hs : S.Regular) (hu : ∀ i, ∀ᵐ z ∂S.μ, len (S.r i z) ≤ R) :
    let M := fun ω => measured (p ω) (T ω) b (W ω)
    let D := fun ω => rawLift (p ω) (T ω) b (W ω) (F ω) j
    let P := fun ω => rawPath (p ω) (T ω) b (F ω) j
    let X := substitute S P
    Borel D ∧ Borel P ∧ X.Regular ∧
    (∀ ω, (D ω).comp (M ω) = P ω) ∧
    (∀ ω y, (Real.exp (W ω) / b) * ‖D ω y‖^2 ≤ j * ‖y‖^2) ∧
    (∀ i l, Integrable (totalChange X i l) S.μ ∧
      (∫ z, totalChange X i l z ∂S.μ) ≤
        nearPrice L (r^j + δ/(1-r)) S.m d R +
          S.μ.real G * (S.m⁻¹ * costScale (Real.sqrt j) R)) := by
  let P := fun ω => rawPath (p ω) (T ω) b (F ω) j
  obtain ⟨hn,hp'⟩ := raw_fields j p T b W F hp ht hw hf
  have hy := regular_substitution S P hp' hs
  refine ⟨hn,hp',hy,?_,?_,?_⟩
  · exact fun ω => raw_factor (p ω) (T ω) b (W ω) (F ω) j hb
  · exact fun ω => raw_lift_cap (p ω) (T ω) b (W ω) (F ω) j hb (ha ω) (hm ω)
  · intro i l
    have hε := add_nonneg (pow_nonneg hr.le j) (div_nonneg hδ (sub_pos.mpr hr').le)
    have hc : ∀ ω x, ‖P ω x‖ ≤ Real.sqrt j * ‖x‖ :=
      fun ω => raw_global j (ha ω) (hm ω)
    refine near_mean S P i l hl hd hε (Real.sqrt_nonneg _) hc hy G hg (hu i) (hu l) ?_
    intro ω hω hz
    obtain ⟨hy',hz'⟩ := hx ω hω hz
    exact ⟨hy'.raw_success j (ha ω) hr hr' hl hk,
      fun x he => hy'.error ((ha ω).contract (T ω)) hr.le hr' hδ (hz' x he) j⟩

#print axioms XuGap.SharpLow.iterative_transport

end XuGap.SharpLow
