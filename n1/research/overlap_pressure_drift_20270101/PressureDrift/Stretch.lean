import PressureDrift.Transport

/-! Choose a pair of matched points on any subinterval shorter than the displacement. The two guard costs add on the same continuous strip. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

variable {α k M a b : ℝ} {G H ξ : ℝ → ℝ}

theorem affordable (t : k ≤ 1) (h : a < b) (u : F.lo ≤ a) (v : b ≤ F.hi)
    (A : Budget F.lo F.hi k M G) (B : Budget F.lo F.hi k M H)
    (s : Stretch F.lo F.hi k a b ξ) :
    ∃ x ∈ Icc a b, G (ξ x) ≤ 2*M/(b-a) ∧ H x ≤ 2*M/(b-a) := by
  have sub : Icc a b ⊆ F.I := Icc_subset_Icc u v
  have m : ContinuousOn (fun x => G (ξ x)) (Icc a b) := A.cont.comp s.cont s.into
  have n := B.cont.mono sub
  have q : (∫ x in a..b, G (ξ x) + H x) ≤ 2*M := by
    have j := A.bound a b u h.le v ξ s
    have e := B.bound a b u h.le v _ (stretch_id t u v)
    have link : uIcc a b ⊆ Icc a b := by rw [uIcc_of_le h.le]
    rw [intervalIntegral.integral_add (m.mono link).intervalIntegrable
      (n.mono link).intervalIntegrable,two_mul]
    exact add_le_add j e
  obtain ⟨x,hx,le⟩ := below_average h (m.add n) q
  exact ⟨x,hx,(le_add_of_nonneg_right (B.pos _ (sub hx))).trans le,
    (le_add_of_nonneg_left (A.pos _ (s.into hx))).trans le⟩

theorem sub_stretch {l r : ℝ} (s : Stretch F.lo F.hi k l r ξ)
    (u : l ≤ a) (v : b ≤ r) : Stretch F.lo F.hi k a b ξ :=
  let sub := Icc_subset_Icc u v
  ⟨fun _ h => s.into (sub h),s.cont.mono sub,fun x hx y hy => s.sep x (sub hx) y (sub hy)⟩

end PressureDrift

#print axioms PressureDrift.affordable
#print axioms PressureDrift.sub_stretch
