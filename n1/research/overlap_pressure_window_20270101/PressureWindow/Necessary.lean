import PressureWindow.Mass

/-! A single pressure weight attaining the floor in the limit gives the row tests. The same proof needs only floors arbitrarily close to the desired endpoint, with a separate sign witness for each. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureWindow

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

theorem late_price (lat : Lattices F j l) (hd : 0 < d) {ε : ℝ} (a : 0 < ε) (t : ℝ) :
    ∀ᶠ i in atTop, -Real.log t / vol S d i ≤ ε := by
  filter_upwards [((vol_top lat S hd).const_mul_atTop a).eventually
    (eventually_ge_atTop (-Real.log t))] with i h
  exact (div_le_iff₀ (zero_lt_one.trans_le (volume_ge_one lat S _))).mpr h

theorem test_of_floors (lat : Lattices F j l) (hd : 0 < d)
    (size : PartitionSize S) (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (ok : ∀ b < η, ∃ u, Light (vol S d) u ∧ AtScaleSign S d C u ∧ RawFloor F d C u b) :
    Test S d C η := by
  intro B ε a
  let w := volume.real (window F C)
  have z : 0 ≤ w := measureReal_nonneg
  let δ := min 1 (ε/2/(w+1))
  have t : 0 < δ := by unfold δ; positivity
  have small : δ ≤ 1 := min_le_left _ _
  have b : w*δ ≤ ε/2 := by
    have q := (le_div_iff₀ (by positivity : 0 < w+1)).mp
      (show δ ≤ ε/2/(w+1) from min_le_right _ _)
    linarith
  obtain ⟨u,k,g,f⟩ := ok (η-ε/2) (sub_lt_self _ (half_pos a))
  filter_upwards [f, g B (ε*δ) (mul_pos a t), k.fade.eventually (gt_mem_nhds (half_pos a)),
    late_price (S := S) lat hd (half_pos a) δ] with i y s e c
  refine ⟨δ*u i,mul_pos t (k.pos i),mul_le_one₀ small (k.pos i).le (k.small i),?_,
    rescale s le_rfl a.le (k.pos i) small le_rfl,?_⟩
  · exact (price (k.pos i) t c e.le).trans (by linarith)
  filter_upwards [y] with N h
  obtain ⟨E,m,r,p,q⟩ := to_band (d := d) (i := i) size hc width t (k.pos i) h
  exact ⟨E,m,r,by change η-ε/2-w*δ ≤ volume.real E at p; linarith,q⟩

end PressureWindow

#print axioms PressureWindow.late_price
#print axioms PressureWindow.test_of_floors
