import PressureDrift.Pair
import PressureDrift.Expense

/-! A single family of guards works for every price threshold and every tolerance. The sign is used before the area hypothesis. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

theorem control (size : PartitionSize S) (sign : EnergyNonneg S) (hd : 0 < d)
    {hc : 0 < C} {width : F.lo+4*C ≤ F.hi} (e : Anchored S d C hc width)
    {k : ℝ} (p : 0 < k) (t : k ≤ 1) :
    ∃ M > 0, ∃ G : ℕ → ℕ → ℝ → ℝ,
      (∀ᶠ i in atTop, ∀ᶠ N in atTop, Budget F.lo F.hi k M (G i N)) ∧
      ∀ W, ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
        Falls F (G i N) (diff S d i N) W ε := by
  obtain ⟨M,m,B,u⟩ := create size e p
  have choose' (i N : ℕ) : ∃ G,
      (∃ g, Holds S d k M B i N g) → Holds S d k M B i N G := by
    by_cases q : ∃ g, Holds S d k M B i N g
    · exact ⟨q.choose,fun _ => q.choose_spec⟩
    · exact ⟨0,fun h => (q h).elim⟩
  choose G v using choose'
  have h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, Holds S d k M B i N (G i N) :=
    u.mono fun i a => a.mono fun N w => v i N w
  refine ⟨M,m,G,h.mono (fun _ s => s.mono fun _ c => c.1),?_⟩
  intro W ε a
  let T := toll F.lo F.hi (rise S.R) B W
  have ht : 0 ≤ T := toll_nonneg F.lt.le _ _ _
  let b := min (1/2 : ℝ) (ε/(2*(T+1)))
  have hb : 0 < b := by unfold b; positivity
  have h₂ : b * (2*(T+1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨D,c,z⟩ := clipped hb (min_le_left _ _)
  have dp : 0 < D := by linarith
  filter_upwards [h,loss_zero size sign hd t m h (ε/(2*D)) (by positivity)] with i hi li
  filter_upwards [hi,li] with N gi q
  have w : price F.lo F.hi (rise S.R) B W b D (velocityAt S d i N) ≤ ε := by
    have v := (le_div_iff₀ (by positivity : 0 < 2*D)).mp q
    change b*T + D*_ ≤ ε
    linarith
  intro x hx y hy xy gx gy
  exact (two_prices size gi hb c z x hx y hy xy gx gy).trans (add_le_add le_rfl w)

end PressureDrift

#print axioms PressureDrift.control
