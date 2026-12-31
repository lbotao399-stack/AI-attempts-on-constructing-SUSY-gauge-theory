import VacuumShare.Frame
import VacuumShare.Root

/-! Recover positive original ratio, controlled deficit and unscaled energy along exactly the same cutoff sequence. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace VacuumShare

variable {X : Model} {x H U r e : ℝ} {i : ℕ} {c : ℕ → ℕ}

theorem invert (g : Frame X) (hx : x ∈ Ioo X.lo X.hi)
    (cap : ∀ N, (X.F i N x).re + (X.FP i N x).re ≤ Real.exp (U*X.V i))
    (t : (sharePair X).At x i c H r e) :
    0 < 1-r ∧ ∃ B ≤ H+U, X.At x i c B (r/(1-r)) (e/(1-r)) := by
  have m := Ioo_subset_Icc_self hx
  have a := fun n => (g.real i (c n) x m).2.1
  have p := fun n => (g.real i (c n) x m).2.2.2.1
  have v := zero_lt_one.trans_le (g.volume_one i)
  have u : Tendsto (fun n => (X.F i (c n) x).re *
      ((X.F i (c n) x).re + (X.FP i (c n) x).re)) atTop (𝓝 (Real.exp (-(X.V i * H)))) :=
    t.vacuum.congr fun n => (real_sum i (c n) g m).1
  have z : Tendsto (fun n => damp ((X.FP i (c n) x).re / (X.F i (c n) x).re)) atTop (𝓝 r) :=
    t.ratio.congr fun n => balanced_ratio i (c n) g m
  obtain ⟨s,B,b,h⟩ := recover_root v a p (fun n => cap (c n)) u z
  have d := (tendsto_const_nhds (x := (1:ℝ))).sub t.ratio
  refine ⟨s,B,b,div_pos t.pos s,h,(t.ratio.div d s.ne').congr ?_,(t.energy.div d s.ne').congr ?_⟩
  · intro n
    exact recover_ratio (raw_nonneg i (c n) g m)
  · intro n
    have hp := raw_nonneg i (c n) g m
    have hn : 0 < 1 - (sharePair X).rat i (c n) x := by
      change 0 < 1 - damp (X.rat i (c n) x)
      rw [complement hp]
      positivity
    change (sharePair X).en i (c n) x / (1 - (sharePair X).rat i (c n) x) = _
    rw [damp_energy _ _ _ _ (g.smooth _ _ _ hx) hp, mul_div_cancel_right₀ _ hn.ne']

theorem sign_bound (g : Frame X) (s : Scaled X) (K : ℝ) (ε : ℝ) (z : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ Ioo X.lo X.hi, ∀ c, StrictMono c →
      ∀ H r e, (sharePair X).At x i c H r e → H ≤ K → -e ≤ ε := by
  obtain ⟨D,h⟩ := sum_bound g
  filter_upwards [s (K+D) ε z] with i hi
  intro x hx c hc H r e t b
  obtain ⟨p,B,j,q⟩ := invert g hx (fun N => h i N x (Ioo_subset_Icc_self hx)) t
  have u := hi x hx c hc _ _ _ q (j.trans (add_le_add_right b _))
  rw [← neg_div,show 1+r/(1-r) = 1/(1-r) by field_simp,mul_one_div] at u
  exact (div_le_div_iff_of_pos_right p).mp u

end VacuumShare

#print axioms VacuumShare.invert
#print axioms VacuumShare.sign_bound
