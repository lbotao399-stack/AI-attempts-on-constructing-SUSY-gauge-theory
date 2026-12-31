import RealSlopes.Mean
import SlopeSelection.Common

/-! Choose the period sequence in measure, then thin cutoffs once at the chosen coupling for all periods. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {X : Model}

open Recon.Family

variable {c : ℕ → ℕ} {D P : ℕ → ℕ → ℂ → ℂ}

theorem real_common (g : RealData X) (s : PairLimit X c D P) (hc : StrictMono c) :
    ∃ q : ℕ → ℕ, StrictMono q ∧
    ∀ᵐ x ∂volume.restrict (coreWindow X),
      ∃ (z : ℕ → ℕ) (e : ℕ → ℝ → ℝ), StrictMono z ∧
        Selected X (c ∘ z) q (deficit X D) (share D P) e x := by
  have hm : TendstoInMeasure (volume.restrict (coreWindow X))
      (sampleLoss X D P 1) atTop (fun _ => (0 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (fun i => (real_integrable_sample g s hc i).aestronglyMeasurable) aestronglyMeasurable_const ?_
    simpa [eLpNorm_one_eq_lintegral_enorm] using real_mean_enorm g s hc
  obtain ⟨q,hq,he⟩ := hm.exists_seq_tendsto_ae
  obtain ⟨θ,hθ,C,hC,k⟩ := real_moment g
  have u := bounded_further (real_deficit_meas g s) hθ hC (k s) q
  obtain ⟨a,p,b,_,A⟩ := real_rates g
  refine ⟨q,hq,?_⟩
  filter_upwards [he, ae_restrict_of_ae_restrict_of_subset (real_core_sub g)
    ((ae_all_iff.2 (seen_ae g s hc)).and u)] with x tx m
  have hx := (m.1 0).1
  obtain ⟨z,v,hz,w⟩ := actual_limits p A hx (c := c)
    (H := fun j => deficit X D j x) (r := fun j => share D P j x)
    (p := fun j => reading X D P 1 j x) fun j => (m.1 j).2
  refine ⟨z,fun i y => reading X D P 1 i y / v i,hz,hx,fun i => (w i).2,?_,m.2⟩
  have td : Tendsto (fun n => reading X D P 1 (q n) x) atTop (𝓝 0) :=
    recover (u := fun n => factor D P 1 (q n) x)
      (show 0 < 4 * Real.pi ^ 2 / 3 / 2 by positivity)
      (fun n => (unit_bounds (q n) (m.1 (q n)).2.pos (m.1 (q n)).2.upper).1) tx
  have tt : Tendsto (fun n => ‖reading X D P 1 (q n) x‖ / a) atTop (𝓝 0) := by
    simpa using td.norm.div_const a
  refine squeeze_zero_norm (fun n => ?_) tt
  · rw [norm_div, Real.norm_eq_abs (v _), abs_of_pos (p.trans_le (w (q n)).1.1)]
    exact div_le_div_of_nonneg_left (norm_nonneg _) p (w (q n)).1.1

theorem real_selection (g : RealData X) :
    ∃ (q : ℕ → ℕ), StrictMono q ∧
      ∀ᵐ x ∂volume.restrict (coreWindow X), ∃ (c : ℕ → ℕ) (H r e : ℕ → ℝ → ℝ),
        StrictMono c ∧ Selected X c q H r e x := by
  obtain ⟨c,hc,D,P,s⟩ := real_extract g id
  obtain ⟨q,hq,t⟩ := real_common g s hc
  refine ⟨q,hq,?_⟩
  filter_upwards [t] with x hx
  obtain ⟨z,e,hz,w⟩ := hx
  exact ⟨c ∘ z,_,_,e,hc.comp hz,w⟩

end RealSlopes

#print axioms RealSlopes.real_common
#print axioms RealSlopes.real_selection
