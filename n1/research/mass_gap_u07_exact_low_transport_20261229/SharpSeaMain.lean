import XuGap.SharpSeaSelected
import XuGap.SharpSeaThreshold
import XuGap.SharpSeaOutput

/-!
# Exact low transport for the actual measured records

An exposure budget on the same sea history supplies one small event.
The substitution leaves the physical signed reading intact and only
changes the designated spectral arguments. The expected change is
bounded even after taking absolute values before summing heights.
-/

noncomputable section
open MeasureTheory XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
open XuGap.Measured.Sea XuGap.OriginalMeasure
namespace XuGap.SharpLow

variable {n k : ℕ} [NeZero n] {I Ω A : Type} [MeasurableSpace Ω] [Fintype A]
    (S : Experiment n I Ω)
    (p : Ω → Site k → Site n × A → ℝ)
    (T : Ω → Site k → Site n × A → Fibre →ₗᵢ[ℂ] Fibre)
    (b : ℝ) (W : Ω → ℝ) {c d L R : ℝ}

theorem original_transport
    (hp : ∀ r a, Measurable fun ω => p ω r a)
    (ht : ∀ r a x i, Measurable fun ω => T ω r a x i)
    (hw : Measurable W) (hb : 0 < b)
    (hc : 0 < c) (hc' : c < 1) (hd : 0 < d)
    (hl : 0 ≤ L) (hk : 1 ≤ (1-c^2)*L^2)
    (G : Set Ω)
    (hx : ∀ ω ∉ G, gaugeDensity S.β (S.D.link ω) ≠ 0 →
      Calibrated (p ω) b ∧ Exposure (p ω) (T ω) b (S.D.link ω) (d^2) c)
    (hs : S.Regular) (hr : ∀ i, ∀ᵐ z ∂S.μ, len (S.r i z) ≤ R) :
    let M := fun ω => measured (p ω) (T ω) b (W ω)
    let E := {ω | ¬ Visible (S.D.link ω) (M ω) (d^2) c}
    let D := fun ω => reconstruct (S.D.link ω) (M ω) (d^2) hc hc'
    let X := substitute S D
    MeasurableSet E ∧ S.μ.real E ≤ S.μ.real G ∧ Borel D ∧ X.Regular ∧
    (∀ ω x, M ω (D ω x) = M ω x) ∧
    (∀ ω ∉ E, ∀ x, Low (basis (S.D.link ω)) (energy (S.D.link ω)) (d^2) x →
      D ω x = x) ∧
    (∀ ω ∉ E, ∀ x, M ω x = 0 → (1-c^2)*d^2*‖x‖^2 ≤ ‖dirac (S.D.link ω) x‖^2) ∧
    (∀ i j, Integrable (totalChange X i j) S.μ ∧
      (∫ z, totalChange X i j z ∂S.μ) ≤
        (d⁻¹ + S.μ.real G * S.m⁻¹) * costScale L R) := by
  let M := fun ω => measured (p ω) (T ω) b (W ω)
  let E := {ω | ¬ Visible (S.D.link ω) (M ω) (d^2) c}
  let D := fun ω => reconstruct (S.D.link ω) (M ω) (d^2) hc hc'
  obtain ⟨hm,he,hp'⟩ := paid_selection S p T b W (d^2) hp ht hw hb hc.le G hx
  have hn : Borel D := reconstruct_borel (d^2) hc hc' S.D.measurable hm
  have hy := regular_substitution S D hn hs
  have hv (ω : Ω) (h : ω ∉ E) : Visible (S.D.link ω) (M ω) (d^2) c :=
    not_not.mp h
  have hcap (ω : Ω) (x : Fine n) : ‖D ω x‖ ≤ L * ‖x‖ :=
    recovered_cap (S.D.link ω) (M ω) (d^2) hc hc' hl hk x
  refine ⟨he,hp',hn,hy,?_,?_,?_,?_⟩
  · exact fun ω x => reconstruct_fixed (S.D.link ω) (M ω) (d^2) hc hc' x
  · exact fun ω h _ h₀ => (hv ω h).fixed hc hc' h₀
  · exact fun ω h _ hz => (hv ω h).gap (sq_pos_of_pos hd) hz
  · intro i j
    exact mean_cost S D hl hcap i j hy hd E he hp' (hr i) (hr j)
      (Filter.Eventually.of_forall fun ω h _ ht' _ h₀ => (hv ω h).mode hc hc' ht' h₀)

#print axioms XuGap.SharpLow.original_transport

end XuGap.SharpLow
