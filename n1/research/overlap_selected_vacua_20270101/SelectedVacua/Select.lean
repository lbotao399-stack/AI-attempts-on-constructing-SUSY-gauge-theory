import SelectedVacua.Recurrent
import PressureRatio.Selection

/-! Adapted from PressureRatio.Selection. The common extractions precede the choice of the coupling. The two last extractions and the deficit bound may depend on it. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SelectedVacua

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio
variable {X : Model} {u : ℕ → ℝ} {c : ℕ → ℕ} {η : ℝ}

theorem select_set (g : Input X u) (v : PanelFloor (panel X u) η)
    {Q : ℝ → Prop} (cond : ∀ᵐ x ∂volume.restrict (coreWindow X), Q x) :
    ∃ E : Set ℝ, MeasurableSet E ∧ η ≤ (volume.restrict (coreWindow X)).real E ∧
      ∀ x ∈ E, Q x ∧ x ∈ Ioo X.lo X.hi ∧
      ∃ (p c : ℕ → ℕ) (H r e : ℕ → ℝ), StrictMono p ∧ StrictMono c ∧
        (∀ n, X.At x (p n) c (H n) (r n) (e n)) ∧
        Tendsto e atTop (𝓝 0) ∧ ∃ B, ∀ n, H n ≤ B := by
  obtain ⟨c,hc,D,P,s⟩ := PressureRatio.extract g id
  change Simultaneous X u c D P at s
  obtain ⟨q,hq,m⟩ := common g s hc
  obtain ⟨E,mE,wE,rE⟩ := recurrent_set g v s hc (cond.and m) hq
  refine ⟨E,mE,wE,?_⟩
  intro x xE
  obtain ⟨⟨a,hx,z,e,hz,w,te⟩,δ,hδ,t,ht,B,j⟩ := rE x xE
  obtain ⟨H,r,f,h⟩ := original_sequence g hx (p := q ∘ t)
    (H := fun n => deficit X (D (q (t n))) (q (t n)) x) (r := fun n => share (D (q (t n))) (P (q (t n))) (q (t n)) x)
    (e := fun n => e (q (t n))) (fun n => w (q (t n)))
    (te.comp ht.tendsto_atTop) hδ j
  exact ⟨a,hx,q ∘ t,c ∘ z,H,r,f,hq.comp ht,hc.comp hz,h⟩

end SelectedVacua

#print axioms SelectedVacua.select_set
