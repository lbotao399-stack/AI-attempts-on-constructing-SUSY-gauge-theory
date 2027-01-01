import PressureDrift.Window

/-! From a bounded-price point at the left entrance, the signed upper test covers every prescribed fraction of the central window. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

theorem fill (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) {G : ℕ → ℕ → ℝ → ℝ} {k M W : ℝ}
    (t : k ≤ 1) (m : 0 < M)
    (a : ∀ᶠ i in atTop, ∀ᶠ N in atTop, Budget F.lo F.hi k M (G i N))
    (z : ∀ R, ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ N in atTop, Falls F (G i N) (diff S d i N) R ε)
    (o : Near F G (diff S d) W (F.lo+C)) :
    AreaTest S d C (2*C) := by
  intro b l ε p
  let δ := (2*C-b)/M
  have u : 0 < δ := div_pos (sub_pos.mpr l) m
  have j : 2*C-δ*M = b := by rw [show δ*M = _ from div_mul_cancel₀ (2*C-b) m.ne'];ring
  filter_upwards [a,z (max W (1/δ)) _ (half_pos p),o _ (half_pos p)] with i v h f
  filter_upwards [v,h,f] with N t₀ h₀ f₀
  obtain ⟨E,y,s,r,w⟩ := discard hc width t t₀ u
  obtain ⟨x,hx,lx,g,e⟩ := f₀
  refine ⟨E,y,s,j.ge.trans r,fun v hv => (diff_iff S).mp ?_⟩
  have q := h₀ x hx v (window_sub hc width (s hv)) (lx.trans (s hv).1)
    (g.trans (le_max_left ..)) ((w v hv).trans (le_max_right ..))
  exact q.trans ((add_le_add e le_rfl).trans_eq (add_halves ε))

end PressureDrift

#print axioms PressureDrift.fill
