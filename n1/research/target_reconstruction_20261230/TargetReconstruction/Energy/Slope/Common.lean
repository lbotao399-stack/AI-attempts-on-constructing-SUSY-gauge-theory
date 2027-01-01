import TargetReconstruction.Energy.Slope.Remove
import TargetReconstruction.Energy.Slope.Further

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Common.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 Fix one cutoff sequence and one period sequence before the coupling.
The final extraction for bounded deficit is allowed to depend on the point. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeDag LatticeDag.Energy

variable {X : Model}

open Recon.Family

variable {c : ℕ → ℕ} {D P d : ℕ → ℕ → ℂ → ℂ}


def Selected (X : Model) (c q : ℕ → ℕ) (H r e : ℕ → ℝ → ℝ) (x : ℝ) : Prop :=
  x ∈ Ioo X.lo X.hi ∧
  (∀ i, X.At x i c (H i x) (r i x) (e i x) ∧ r i x ≤ 1) ∧
  Tendsto (fun n => e (q n) x) atTop (𝓝 0) ∧
  ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ B, ∀ n, H (q (t n)) x ≤ B

theorem common (g : Facts X) (s : Raw X c D P d) (hc : StrictMono c) :
    ∃ q : ℕ → ℕ, StrictMono q ∧
    ∀ᵐ x ∂volume.restrict (coreWindow X),
      Selected X c q (deficit X D) (share D P) (reading X D P d) x := by
  have hm : TendstoInMeasure (volume.restrict (coreWindow X))
      (sampleLoss X D P d) atTop (fun _ => (0 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (fun i => (integrable_sample g s hc i).aestronglyMeasurable) aestronglyMeasurable_const ?_
    simpa [eLpNorm_one_eq_lintegral_enorm] using mean_enorm g s hc
  obtain ⟨q,hq,he⟩ := hm.exists_seq_tendsto_ae
  obtain ⟨θ,hθ,C,hC,k⟩ := moment g
  have u := bounded_further (deficit_meas g s) hθ hC (k s) q
  obtain ⟨a,p,b,_,A⟩ := rates g
  refine ⟨q,hq,?_⟩
  filter_upwards [he, ae_restrict_of_ae_restrict_of_subset (core_sub g)
    ((ae_all_iff.2 (almost_at g s hc)).and u)] with x tx m
  have hx := (m.1 0).1
  refine ⟨hx,fun i => (m.1 i).2,?_,m.2⟩
  apply recover (x := fun n => reading X D P d (q n) x) (u := fun n => factor D P d (q n) x)
    (show 0 < 4 * Real.pi ^ 2 / 3 * a / 2 by positivity) _ tx
  exact fun n => (factor_bounds g p A s (q n) (Ioo_subset_Icc_self hx)
    (m.1 (q n)).2.1.pos (m.1 (q n)).2.2).1

theorem selection (g : Facts X) :
    ∃ (c q : ℕ → ℕ), StrictMono c ∧ StrictMono q ∧ ∃ H r e,
      ∀ᵐ x ∂volume.restrict (coreWindow X), Selected X c q H r e x := by
  obtain ⟨c,hc,D,P,d,s⟩ := extract g id
  obtain ⟨q,hq,t⟩ := common g s hc
  exact ⟨c,q,hc,hq,_,_,_,t⟩

end SlopeSelection
