import VacuumShare.Finite
import VacuumShare.Ticket

/-! The original single P point pays for an exponential moment of the real deficit on the comparison interval. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace VacuumShare

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

def fee (S : Disk F) (θ : ℝ) (i N : ℕ) (x : ℝ) :=
  Real.exp (θ * -(Real.log ‖S.FP i N x‖ / S.L i ^ 4))

theorem late_expense (size : PartitionSize S) (floor : LateFloor S d)
    (hc : 0 < C) (width : F.lo + 4*C ≤ F.hi) :
    ∃ θ > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      IntegrableOn (fee S θ (i*d) N) (window F C) ∧
      (∫ x in window F C, fee S θ (i*d) N x) ≤ M := by
  obtain ⟨U,h⟩ := size
  obtain ⟨A,a⟩ := floor
  obtain ⟨θ,hθ,B,hB,m⟩ := Recon.analyticMoment S.R S.pos U A
  have sub := window_sub hc width
  have s : window F C ⊆ Icc (-(S.R/8)) (S.R/8) :=
    sub.trans (Icc_subset_Icc (by linarith [S.lo,S.pos]) S.hi)
  refine ⟨θ,hθ,B.toReal, ENNReal.toReal_nonneg,?_⟩
  filter_upwards [a] with i hi
  filter_upwards [hi] with N u
  obtain ⟨x,hx,t⟩ := u
  have v : 0 < S.L (i*d)^4 := pow_pos (Energy.side_pos F.lo _) _
  obtain ⟨_,p,b⟩ := h (i*d) N
  have j := m _ v _ p (fun z hz => (b z hz).2) ⟨x,abs_le.mpr
    ⟨by linarith [S.pos,S.lo,hx.1],hx.2.trans S.hi⟩,t⟩
  have w : ContinuousOn (fee S θ (i*d) N) (window F C) := by
    have f := (p.continuousOn.comp Complex.continuous_ofReal.continuousOn (inside S)).norm
    exact (continuousOn_const.mul ((f.log (fun x hx =>
      (norm_pos_P (S := S) hx _ _).ne')).div_const _).neg).rexp |>.mono sub
  have z : (∫⁻ x in window F C, ENNReal.ofReal (fee S θ (i*d) N x)) ≤ B :=
    (lintegral_mono_set s).trans j
  refine ⟨w.integrableOn_Icc,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (f := fee S θ (i*d) N) (.of_forall fun x => (Real.exp_pos _).le)
    (w.aestronglyMeasurable measurableSet_Icc)]
  exact ENNReal.toReal_mono hB z

end VacuumShare

#print axioms VacuumShare.late_expense
