import ChargeLimit.AnchorMargin

/-! All additional tests in the common-coefficient route can be performed on finite signed panels with the prescribed nested quantifiers. The comparison can also be bounded using only differences between panels. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

open Coordinates (Stage nested)
open Reconstruction (Patch Sampled decoded)
open Tubes
variable {B : TestFamily} {L : Regulators} {g : Test} {A : ∀ k, Patch k} {m m' : Word → ℂ}

theorem Port.compare (p : Port B) {ι : Type} {l : Filter ι} {M : ι → Word → ℂ} {δ : ℝ}
    (hm : Screen.Wordwise l M m) (hc : ∃ᶠ i in l, p.Accuracy (M i) m' δ) :
    p.Accuracy m m' δ := by
  intro j
  let F := fun (m : Word → ℂ) (x : Fit) => atFit m (p.probe j) x - atFit m' (p.probe j) x
  have he (x : Fit) (h : ∀ i, p.Accuracy (M i) m' δ → ‖F (M i) x‖ ≤ δ^2) : ‖F m x‖ ≤ δ^2 :=
    le_of_tendsto_of_frequently ((moving hm (tendsto_const_nhds (x:=x)) (p.probe j)).sub_const
      (atFit m' (p.probe j) x)).norm (hc.mono h)
  exact ⟨he _ (fun _ h => (h j).1),fun k => he _ (fun _ h => (h j).2.1 k),
    fun a b ha => ⟨he _ (fun _ h => ((h j).2.2 a b ha).1),he _ (fun _ h => ((h j).2.2 a b ha).2)⟩⟩

def Measured (B : TestFamily) (A : ∀ k, Patch k) (L : Regulators) :=
  Sampled A L ∧ LocalMoments (decoded A L) ∧ VacuumBounds (decoded A L) ∧
    ∃ p : Port B, p.Guard nested (Screen.panel A L) ∧ p.Trials nested (Screen.panel A L)

theorem measured_iff : Measured B A L ↔ Pass B A L := by
  unfold Measured Pass Four
  refine and_congr_right fun hs => ?_
  rw [hs.decoded_eq]
  simp only [Port.guard_iff _ (OneField.panel_limit hs)]

variable (hg : Before g) (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD L.table g)
include hg hi he

theorem measured_criterion (B : TestFamily) (A : ∀ k, Patch k) :
    Measured B A L ↔ ∃ z y w, WardLimit B L z y w := by
  rw [measured_iff,decision hg hi he]

theorem Measured.construct (h : Measured B A L) : Paper.SuperYangMills :=
  (measured_iff.mp h).construct hg hi he

end ChargeLimit.Stability
