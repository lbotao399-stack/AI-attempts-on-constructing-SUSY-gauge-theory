import PressureRatio.Crossing

/-! On the recurrent subsequence, undo the two changes of ratio before passing to large volume. No upper bound on the returned ratios uniform in the period is needed. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

variable {X : Model} {u : ℕ → ℝ} {t x H r e : ℝ} {i : ℕ} {c : ℕ → ℕ}

theorem original_sequence (g : Input X u) {x : ℝ} (hx : x ∈ Ioo X.lo X.hi)
    {p c : ℕ → ℕ} {H r e : ℕ → ℝ}
    (w : ∀ n, (row X (u (p n))).At x (p n) c (H n) (r n) (e n))
    (he : Tendsto e atTop (𝓝 0)) {δ B : ℝ} (hδ : 0 < δ)
    (j : ∀ n, δ < 1-r n ∧ H n ≤ B) :
    ∃ a b f : ℕ → ℝ, (∀ n, X.At x (p n) c (a n) (b n) (f n)) ∧
      Tendsto f atTop (𝓝 0) ∧ ∃ M, ∀ n, a n ≤ M := by
  obtain ⟨U,h⟩ := undo g
  choose a ha hb using fun n => (h (p n) x hx _ _ _ _ (w n)).2
  refine ⟨a,_,_,hb,?_,B+U,fun n => (ha n).trans (add_le_add_right (j n).2 U)⟩
  have t : Tendsto (fun n => ‖e n‖ / δ) atTop (𝓝 0) := by simpa using he.norm.div_const δ
  refine squeeze_zero_norm (fun n => ?_) t
  rw [norm_div,Real.norm_eq_abs (1-r n),abs_of_pos (hδ.trans (j n).1)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (j n).1.le

theorem select (g : Input X u) (v : detected (panel X u))
    {Q : ℝ → Prop} (cond : ∀ᵐ x ∂volume.restrict (coreWindow X), Q x) :
    ∃ x, Q x ∧ x ∈ Ioo X.lo X.hi ∧
      ∃ (p c : ℕ → ℕ) (H r e : ℕ → ℝ), StrictMono p ∧ StrictMono c ∧
        (∀ n, X.At x (p n) c (H n) (r n) (e n)) ∧
        Tendsto e atTop (𝓝 0) ∧ ∃ B, ∀ n, H n ≤ B := by
  obtain ⟨c,hc,D,P,s⟩ := PressureRatio.extract g id
  change Simultaneous X u c D P at s
  obtain ⟨q,hq,m⟩ := common g s hc
  obtain ⟨x,⟨a,hx,z,e,hz,w,te⟩,δ,hδ,t,ht,B,j⟩ := recurrent g v s hc (cond.and m) hq
  obtain ⟨H,r,f,h⟩ := original_sequence g hx (p := q ∘ t)
    (H := fun n => deficit X (D (q (t n))) (q (t n)) x) (r := fun n => share (D (q (t n))) (P (q (t n))) (q (t n)) x)
    (e := fun n => e (q (t n))) (fun n => w (q (t n)))
    (te.comp ht.tendsto_atTop) hδ j
  exact ⟨x,a,hx,q ∘ t,c ∘ z,H,r,f,hq.comp ht,hc.comp hz,h⟩

end PressureRatio

#print axioms PressureRatio.original_sequence
#print axioms PressureRatio.select
