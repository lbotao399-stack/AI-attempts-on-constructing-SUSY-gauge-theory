import PressureWindow.Diagonal

/-! Recover every strict floor from a single pair of comparison and sign estimates. The signs hold on the original strip and for every limit, including at arbitrarily large ratios. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureWindow

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

theorem amount {a : ℕ → ℝ} (t : Tendsto a atTop (𝓝 0)) (η : ℝ) :
    Tendsto (fun i => (η-(a i)^2)/(1+a i)) atTop (𝓝 η) := by
  have q : Tendsto (fun i => (η-(a i)^2)/(1+a i)) atTop (𝓝 ((η-0^2)/(1+0))) :=
    (tendsto_const_nhds.sub (t.pow 2)).div (tendsto_const_nhds.add t) (by norm_num)
  simpa using q

theorem covers_of_test (lat : Lattices F j l) (hd : 0 < d)
    (size : PartitionSize S) (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) (h : Test S d C η) :
    ∃ u, Covers S d C η u := by
  obtain ⟨a,v,p,t,g,y⟩ := diagonal lat hd size hc width h
  refine ⟨v,⟨fun i => (g i).1,fun i => (g i).2,?_⟩,?_,?_⟩
  · have z : Tendsto (fun i => 2*a i) atTop (𝓝 0) := by simpa using t.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
      (.of_forall fun i => ?_) (y.mono fun i k => k.2.2.1)
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (g i).1.le (g i).2)) (by unfold vol; positivity)
  · have k : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨t,.of_forall p⟩
    intro B ε r
    filter_upwards [k.inv_tendsto_nhdsGT_zero.eventually (eventually_ge_atTop B),
      t.eventually (gt_mem_nhds r),y] with i b w z
    intro x hx c hc' H q e lim cut
    exact (z.2.2.2.1 x hx c hc' H q e lim (cut.trans b)).trans
      (mul_le_mul_of_nonneg_right w.le (add_nonneg zero_le_one (mul_nonneg (g i).1.le lim.pos.le)))
  intro b hb
  filter_upwards [y,(amount t η).eventually (lt_mem_nhds hb)] with i e m
  filter_upwards [e.2.2.2.2] with N w
  exact m.le.trans w

theorem uniform_iff (lat : Lattices F j l) (hd : 0 < d)
    (size : PartitionSize S) (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) :
    (∃ u, Covers S d C η u) ↔ Test S d C η := by
  refine ⟨?_,covers_of_test lat hd size hc width⟩
  rintro ⟨u,p,s,t⟩
  exact test_of_floors lat hd size hc width (fun b e => ⟨u,p,s,t b e⟩)

theorem comparison (h : Covers S d C η u) (p : 0 < η) : Comparison S d C u :=
  ⟨h.1,η/2,half_pos p,h.2.2 _ (half_lt_self p)⟩

end PressureWindow

#print axioms PressureWindow.amount
#print axioms PressureWindow.covers_of_test
#print axioms PressureWindow.uniform_iff
#print axioms PressureWindow.comparison
