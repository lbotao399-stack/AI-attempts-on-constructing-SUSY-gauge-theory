import PressureRatio.Mean

/-! Thin the periods in measure. A second countable extraction acts on the original bare secants at the chosen real coupling. It takes place only after the first extraction. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

variable {X : Model} {u : ℕ → ℝ} {t x H r e : ℝ} {i : ℕ} {c : ℕ → ℕ}

open Recon.Family

variable {D P : Limits}

theorem seen (g : Input X u) (s : Simultaneous X u c D P) (hc : StrictMono c) (i : ℕ) :
    ∀ᵐ x ∂volume.restrict (Icc X.lo X.hi), x ∈ Ioo X.lo X.hi ∧
      Seen (panel X u) x i c (deficit X (D i) i x) (share (D i) (P i) i x)
        (reading (row X (u i)) (D i) (P i) 1 i x) := by
  filter_upwards [seen_ae (at_row g i) (s i) hc i] with x hx
  obtain ⟨h,a,b,k,d,l⟩ := hx
  exact ⟨h,a,b,k,d,l⟩

theorem common (g : Input X u) (s : Simultaneous X u c D P) (hc : StrictMono c) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∀ᵐ x ∂volume.restrict (coreWindow X),
      x ∈ Ioo X.lo X.hi ∧ ∃ (z : ℕ → ℕ) (e : ℕ → ℝ), StrictMono z ∧
      (∀ i, (row X (u i)).At x i (c ∘ z) (deficit X (D i) i x) (share (D i) (P i) i x) (e i)) ∧
      Tendsto (e ∘ q) atTop (𝓝 0) := by
  obtain ⟨q,hq,he⟩ := (in_measure g s hc).exists_seq_tendsto_ae
  obtain ⟨a,ha,b,_,A⟩ := panel_rates g
  have sub : coreWindow X ⊆ Icc X.lo X.hi :=
    Icc_subset_Icc (le_add_of_nonneg_right g.raw.C₁.le) (sub_le_self _ g.raw.C₁.le)
  refine ⟨q,hq,?_⟩
  filter_upwards [he,ae_restrict_of_ae_restrict_of_subset sub
    (ae_all_iff.2 (seen g s hc))] with x tx m
  let f (i : ℕ) := reading (row X (u i)) (D i) (P i) 1 i x
  have hx := (m 0).1
  obtain ⟨z,v,hz,w⟩ := actual_limits ha A hx (c := c)
    (H := fun i => deficit X (D i) i x) (r := fun i => share (D i) (P i) i x)
    (p := f) fun i => (m i).2
  refine ⟨hx,z,fun i => f i / v i,hz,fun i => ?_,?_⟩
  · obtain ⟨l,k,d,h⟩ := (w i).2.1
    exact ⟨l,k,d,h⟩
  have td : Tendsto (fun n => f (q n)) atTop (𝓝 0) :=
    recover (u := fun n => factor (D (q n)) (P (q n)) 1 (q n) x)
      (show 0 < 4 * Real.pi ^ 2 / 3 / 2 by positivity)
      (fun n => (unit_bounds (q n) (m (q n)).2.pos (m (q n)).2.upper).1) tx
  have tt : Tendsto (fun n => ‖f (q n)‖ / a) atTop (𝓝 0) := by
    simpa using td.norm.div_const a
  refine squeeze_zero_norm (fun n => ?_) tt
  dsimp only [comp_apply]
  rw [norm_div,Real.norm_eq_abs (v _),abs_of_pos (ha.trans_le (w (q n)).1.1)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) ha (w (q n)).1.1

end PressureRatio

#print axioms PressureRatio.seen
#print axioms PressureRatio.common
