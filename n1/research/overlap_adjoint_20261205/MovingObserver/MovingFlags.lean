import MovingLine
import MovingCells

/-! Actual signed Wick matching, whole-height choices, coupled weights
and joint cells on measurable histories. -/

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

theorem measurable_entries
    (hd : Measurable (fun ω => overlap (g ω)))
    (hz : ∀ j, Measurable fun ω => z ω j)
    (hk : ∀ p i j, MeasurableSet {u : Ω × ℝ | (k p u.1 u.2 i j).1 = true} ∧
      MeasurableSet {u : Ω × ℝ | (k p u.1 u.2 i j).2 = true})
    (p : Plan d) (i : Fin d) (c : Ω → ℝ) (hc : Measurable c) :
    Measurable (fun ω => flagged s g d z k p ω i (c ω)) := by
  obtain ⟨v,u,hvu⟩ := positions d p id i
  have hv := measurable_line g hd s.mass c hc (fun ω => k p ω (c ω) v u)
    ⟨(hk p v u).1.preimage (measurable_id.prodMk hc),
      (hk p v u).2.preimage (measurable_id.prodMk hc)⟩ _ _ (hz v) (hz u)
  rcases hvu with h|h
  · simpa only [flagged,h] using hv
  · simpa only [flagged,h] using hv.neg

theorem measurable_flags
    (hd : Measurable (fun ω => overlap (g ω)))
    (hz : ∀ j, Measurable fun ω => z ω j)
    (hz' : ∀ j, Measurable fun ω => z' ω j)
    (hk : ∀ p i j, MeasurableSet {u : Ω × ℝ | (k p u.1 u.2 i j).1 = true} ∧
      MeasurableSet {u : Ω × ℝ | (k p u.1 u.2 i j).2 = true})
    (hc : ∀ p q, MeasurableSet {u : Ω × (Fin d → ℝ) × (Fin d → ℝ) |
      cell p u.1 u.2.1 = cell q u.1 u.2.2})
    (hw : ∀ p, Measurable (fun u : Ω × (Fin d → ℝ) => w p u.1 u.2))
    (ht : ∀ ω, ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (g ω)),
      cell p ω f ∈ t ω) :
    Measurable (flagError s g d z z' k cell w t) := by
  unfold flagError variation binDelta
  refine measurable_cells g d cell t hd
    (fun p ω f => w p ω f * ((∏ i, flagged s g d z k p ω i (f i)) -
      ∏ i, flagged s g d z' k p ω i (f i))) ?_ hc ht
  intro p f hf
  have hf' : Measurable f := measurable_pi_iff.mpr hf
  exact ((hw p).comp (measurable_id.prodMk hf')).mul
    ((Finset.measurable_prod _ (fun i _ => measurable_entries s g d z k hd hz hk p i _ (hf i))).sub
      (Finset.measurable_prod _ (fun i _ => measurable_entries s g d z' k hd hz' hk p i _ (hf i))))

#print axioms XuGap.MovingObserver.measurable_entries
#print axioms XuGap.MovingObserver.measurable_flags

end XuGap.MovingObserver
