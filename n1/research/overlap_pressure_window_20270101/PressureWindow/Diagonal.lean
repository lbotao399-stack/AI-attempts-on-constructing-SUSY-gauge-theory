import PressureWindow.Necessary

/-! Choose one weight for the whole family by a diagonal choice on the period axis. Giving the sign estimate a squared tolerance pays for the later factor a, even at arbitrarily large limiting ratios. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureWindow

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

def Strong (S : Disk F) (d : ℕ) (C η a : ℝ) (i : ℕ) (v : ℝ) : Prop :=
  0 < v ∧ v ≤ 1 ∧ -Real.log v / vol S d i ≤ 2*a ∧
    SignRow S d C a⁻¹ a v i ∧
    ∀ᶠ N in atTop, (η-a^2)/(1+a) ≤ ∫ x in window F C, part F v (i*d) N x

theorem strengthen (size : PartitionSize S) (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    {i : ℕ} {a : ℝ} (p : 0 < a) (l : a ≤ 1) (e : -Real.log a / vol S d i ≤ a)
    (h : Pass S d C η a⁻¹ (a^2) i) : ∃ v, Strong S d C η a i v := by
  obtain ⟨t,b,r,y,s,f⟩ := h
  refine ⟨a*t,mul_pos p b,mul_le_one₀ l b.le r,
    price b p e (y.trans (by nlinarith)),rescale s le_rfl p.le b l (by rw [pow_two]),?_⟩
  filter_upwards [f] with N m
  exact from_band size hc width p b m

theorem diagonal (lat : Lattices F j l) (hd : 0 < d)
    (size : PartitionSize S) (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (h : Test S d C η) :
    ∃ (a v : ℕ → ℝ), (∀ i, 0 < a i) ∧ Tendsto a atTop (𝓝 0) ∧
      (∀ i, 0 < v i ∧ v i ≤ 1) ∧ ∀ᶠ i in atTop, Strong S d C η (a i) i (v i) := by
  classical
  have ready (a : ℝ) (p : 0 < a) :
      ∀ᶠ i in atTop, -Real.log a / vol S d i ≤ a ∧ Pass S d C η a⁻¹ (a^2) i :=
    (late_price lat hd p a).and (h a⁻¹ (a^2) (pow_pos p _))
  obtain ⟨a,pa,lim,m⟩ := slow _ ready
  have g : ∀ᶠ i in atTop, ∃ v, Strong S d C η (a i) i v := by
    filter_upwards [m,lim.eventually (gt_mem_nhds zero_lt_one)] with i b t
    exact strengthen size hc width (pa i) t.le b.1 b.2
  have choices (i : ℕ) : ∃ v, (0 < v ∧ v ≤ 1) ∧
      ((∃ w, Strong S d C η (a i) i w) → Strong S d C η (a i) i v) := by
    by_cases b : ∃ w, Strong S d C η (a i) i w
    · obtain ⟨v,q⟩ := b
      exact ⟨v,⟨q.1,q.2.1⟩,fun _ => q⟩
    exact ⟨1,⟨one_pos,le_rfl⟩,fun e => (b e).elim⟩
  choose v b z using choices
  exact ⟨a,v,pa,lim,b,g.mono fun i => z i⟩

end PressureWindow

#print axioms PressureWindow.strengthen
#print axioms PressureWindow.diagonal
