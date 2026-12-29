import MovingFlags

/-! Measurability under the original positive Majorana sea. No spectral
assertion is needed on the complement of the admitted set. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open MeasureTheory XuGap.PositiveHistory XuGap.OriginalMeasure
open scoped Matrix.L2OpNorm

variable (s : ActualU1ResidualStage) {Ω τ : Type*} [MeasurableSpace Ω] [DecidableEq τ]
  (g : Ω → s.reference.gaugeConfig) (d : ℕ)
  (z z' : Ω → Fin (2*d) → s.reference.slots → ℂ)
  (k : Plan d → Ω → ℝ → Fin (2*d) → Fin (2*d) → Bool × Bool)
  (cell : Plan d → Ω → (Fin d → ℝ) → τ)
  (w : Plan d → Ω → (Fin d → ℝ) → ℂ) (t : Ω → Finset τ)

theorem supported_measurable (ν : Measure Ω) (G : Set Ω)
    (hG : MeasurableSet G) (ha : ∀ᵐ ω ∂ν, ω ∈ G)
    (Y : Ω → ℝ) (hY : Measurable (G.restrict Y)) :
    AEStronglyMeasurable Y ν := by
  have he := MeasurableEmbedding.subtype_coe hG
  have hm := he.measurable_extend hY (measurable_const (a := (0:ℝ)))
  apply hm.aestronglyMeasurable.congr
  filter_upwards [ha] with ω hw
  exact he.injective.extend_apply _ _ ⟨ω,hw⟩

theorem supported_flags (ν : Measure Ω) (hg : Measurable g)
    (hz : ∀ j, Measurable fun ω => z ω j)
    (hz' : ∀ j, Measurable fun ω => z' ω j)
    (hk : ∀ p i j, MeasurableSet {u : Ω × ℝ | (k p u.1 u.2 i j).1 = true} ∧
      MeasurableSet {u : Ω × ℝ | (k p u.1 u.2 i j).2 = true})
    (hc : ∀ p q, MeasurableSet {u : Ω × (Fin d → ℝ) × (Fin d → ℝ) |
      cell p u.1 u.2.1 = cell q u.1 u.2.2})
    (hw : ∀ p, Measurable (fun u : Ω × (Fin d → ℝ) => w p u.1 u.2))
    (ht : ∀ ω, ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (g ω)),
      cell p ω f ∈ t ω) :
    AEStronglyMeasurable (flagError s g d z z' k cell w t) (sea s.reference ν g s.mass) := by
  let G := {ω | gaugeDensity s.reference.beta (g ω) ≠ 0}
  have hG : MeasurableSet G :=
    (XuGap.ActualU1GaugeContinuityU01.gaugeDensity_continuous s.reference.beta).measurable.comp hg
      (isClosed_singleton (x := (0:ℝ))).isOpen_compl.measurableSet
  refine supported_measurable _ G hG (stage_admitted s ν g hg) _ ?_
  have hu : Measurable (fun ω : G => (ω:Ω)) := measurable_subtype_coe
  have hd := measurable_original (fun ω : G => g ω) (hg.comp hu)
    s.reference.beta (fun ω => ω.property)
  have hv : Measurable (fun x : G × ℝ => ((x.1:Ω),x.2)) :=
    (hu.comp measurable_fst).prodMk measurable_snd
  exact measurable_flags s (fun ω : G => g ω) d (fun ω => z ω) (fun ω => z' ω)
    (fun p ω => k p ω) (fun p ω => cell p ω) (fun p ω => w p ω) (fun ω => t ω)
    hd (fun j => (hz j).comp hu) (fun j => (hz' j).comp hu)
    (fun p i j => ⟨(hk p i j).1.preimage hv,(hk p i j).2.preimage hv⟩)
    (fun p q => (hc p q).preimage ((hu.comp measurable_fst).prodMk measurable_snd))
    (fun p => (hw p).comp ((hu.comp measurable_fst).prodMk measurable_snd))
    (fun ω => ht ω)

#print axioms XuGap.MovingObserver.supported_measurable
#print axioms XuGap.MovingObserver.supported_flags

end XuGap.MovingObserver
