import SignedPressure.Anchor
import SignedPressure.Finite

/-! Even a constant upper bound on the signed integral gives a simultaneous point. We need only the bound one, with the magnetic floor and the joint exponential upper estimate. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SignedPressure

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua PressureWindow Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

theorem ticket_mean (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (size : PartitionSize S) (floor : LateFloor S d)
    (f : ∀ᶠ i in atTop, ∀ᶠ N in atTop, (∫ x in window F C, diff S d i N x) ≤ 1) :
    Anchored S d C hc width := by
  obtain ⟨θ,t,M,_,r⟩ := late_expense size floor hc width
  obtain ⟨U,s⟩ := size
  let B := (θ+2*M)/(F.lo+4*C-C-(F.lo+C))
  refine ⟨|B/θ+U|,abs_nonneg _,?_⟩
  filter_upwards [f,r] with i b p
  filter_upwards [b,p] with N y q
  have z : ContinuousOn (fee S θ (i*d) N) (window F C) := by
    have c := ((s (i*d) N).2.1.continuousOn.comp
      Complex.continuous_ofReal.continuousOn (VacuumShare.inside S)).norm
    exact (continuousOn_const.mul ((c.log (fun x hx =>
      (norm_pos_P (S := S) hx _ _).ne')).div_const _).neg).rexp |>.mono (window_sub hc width)
  have u : F.lo+C < F.lo+4*C-C := by linarith
  have a := (diff_cont (S := S) ⟨U,s⟩ d i N).mono (window_sub hc width)
  obtain ⟨x,hx,k⟩ := below_ticket u t a z y q.2
  have j := window_sub hc width hx
  rw [diff_eq S j] at k
  have v := (s (i*d) N).2.2 x (VacuumShare.inside S j)
  have g : x ∈ (strip F hc width).I :=
    ⟨(le_add_of_nonneg_right hc.le).trans hx.1,hx.2.trans (sub_le_self _ hc.le)⟩
  exact ⟨x,g,common_cap t (pow_pos (Energy.side_pos F.lo _) _)
    (norm_pos_A (S := S) j _ _) (norm_pos_P (S := S) j _ _) v.1 v.2 k⟩

end SignedPressure

#print axioms SignedPressure.ticket_mean
