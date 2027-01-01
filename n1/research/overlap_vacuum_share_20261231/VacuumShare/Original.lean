import VacuumShare.Crossing

/-! On the same two subsequences the original ratio, deficit and energy have the required limits. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon.Family

namespace VacuumShare

variable {X : Model}

theorem raw_sub (g : Frame X) {x : ℝ} (hx : x ∈ Ioo X.lo X.hi)
    {p c : ℕ → ℕ} {H r e : ℕ → ℝ}
    (w : ∀ n, (sharePair X).At x (p n) c (H n) (r n) (e n))
    (he : Tendsto e atTop (𝓝 0)) {δ B : ℝ} (hδ : 0 < δ)
    (j : ∀ n, δ < 1-r n ∧ H n ≤ B) :
    ∃ a b f : ℕ → ℝ, (∀ n, X.At x (p n) c (a n) (b n) (f n)) ∧
      Tendsto f atTop (𝓝 0) ∧ ∃ M, ∀ n, a n ≤ M := by
  obtain ⟨U,h⟩ := sum_bound g
  choose a ha hb using fun n => (invert g hx (fun N => h (p n) N x (Ioo_subset_Icc_self hx)) (w n)).2
  refine ⟨a,_,_,hb,?_,B+U,fun n => (ha n).trans (add_le_add_right (j n).2 U)⟩
  have t : Tendsto (fun n => ‖e n‖ / δ) atTop (𝓝 0) := by simpa using he.norm.div_const δ
  refine squeeze_zero_norm (fun n => ?_) t
  rw [norm_div,Real.norm_eq_abs (1-r n),abs_of_pos (hδ.trans (j n).1)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (j n).1.le

theorem choose_auxiliary (g : Frame X) (u : RealData (sharePair X)) (v : detected (sharePair X))
    {Q : ℝ → Prop} (cond : ∀ᵐ x ∂volume.restrict (coreWindow (sharePair X)), Q x) :
    ∃ x, Q x ∧ x ∈ Ioo X.lo X.hi ∧
      ∃ (p c : ℕ → ℕ) (H r e : ℕ → ℝ), StrictMono p ∧ StrictMono c ∧
        (∀ n, X.At x (p n) c (H n) (r n) (e n)) ∧
        Tendsto e atTop (𝓝 0) ∧ ∃ B, ∀ n, H n ≤ B := by
  obtain ⟨c,hc,D,P,s⟩ := real_extract u id
  change PairLimit (sharePair X) c D P at s
  obtain ⟨q,hq,m⟩ := real_common u s hc
  obtain ⟨x,⟨a,z,e,hz,hx,w,te,_⟩,δ,hδ,t,ht,B,j⟩ := crossing g u v s hc (cond.and m) hq
  obtain ⟨H,r,f,h⟩ := raw_sub g hx (p := q ∘ t)
    (H := fun n => deficit (sharePair X) D (q (t n)) x) (r := fun n => share D P (q (t n)) x)
    (e := fun n => e (q (t n)) x) (fun n => (w (q (t n))).1)
    (te.comp ht.tendsto_atTop) hδ j
  exact ⟨x,a,hx,q ∘ t,c ∘ z,H,r,f,hq.comp ht,hc.comp hz,h⟩

end VacuumShare

#print axioms VacuumShare.raw_sub
#print axioms VacuumShare.choose_auxiliary
