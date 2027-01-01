import PressureDrift.Rate

/-! At a fixed period, simultaneous lower bounds on the two partition functions give a bound on the bare energy. Its size may depend on the period. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

theorem disk_estimate {R B L : ℝ} {f : ℂ → ℂ} {x : ℝ}
    (h : 0 < R) (r : |x| ≤ R/8)
    (u : DifferentiableOn ℂ f (Metric.ball 0 R))
    (cap : ∀ z ∈ Metric.ball (0:ℂ) R, ‖f z‖ ≤ B)
    (l : 0 < L) (k : L ≤ ‖f x‖) :
    |(logDeriv f x).re| ≤ B/(R/2)/L := by
  have c : Metric.closedBall (x:ℂ) (R/2) ⊆ Metric.ball 0 R := by
    intro y hy
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    have t := dist_triangle y (x:ℂ) 0
    rw [dist_zero_right (x:ℂ),Complex.norm_real,Real.norm_eq_abs] at t
    linarith
  have q : ‖deriv f (x:ℂ)‖ ≤ B/(R/2) :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos h)
      (u.diffContOnCl_ball c) (fun z hz => cap z (c (Metric.sphere_subset_closedBall hz)))
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [logDeriv_apply,norm_div]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) l k).trans (div_le_div_of_nonneg_right q l.le)

theorem energy_cap (size : PartitionSize S) {a : ℝ} (t : 0 < a)
    (rate : ∀ d i N, ∀ x ∈ Ioo F.lo F.hi, ∃ v ≥ a,
      velocityAt S d i N x = v * energy (F.tr x) (i*d) N)
    (d i : ℕ) {L : ℝ} (l : 0 < L) :
    ∃ M : ℝ, ∀ N x, x ∈ Ioo F.lo F.hi → L ≤ ‖S.F (i*d) N x‖ →
      L ≤ ‖S.FP (i*d) N x‖ → |energy (F.tr x) (i*d) N| ≤ M := by
  obtain ⟨U,r⟩ := size
  let V := vol S d i
  have v : 0 < V := pow_pos (Energy.side_pos F.lo _) _
  let B := Real.exp (U*V)/(S.R/2)/L/V
  refine ⟨(B+B)/a, fun N x hx p q => ?_⟩
  have e : |x| ≤ S.R/8 := by
    rw [abs_of_nonneg (S.lo.trans hx.1.le)]
    exact hx.2.le.trans S.hi
  obtain ⟨u,w,h⟩ := r (i*d) N
  have f := disk_estimate S.pos e u (fun z hz => (h z hz).1) l p
  have g := disk_estimate S.pos e w (fun z hz => (h z hz).2) l q
  obtain ⟨b,j,s⟩ := rate d i N x hx
  apply (le_div_iff₀ t).mpr
  refine (mul_le_mul_of_nonneg_left j (abs_nonneg _)).trans ?_
  rw [mul_comm,← abs_of_pos (t.trans_le j),← abs_mul,← s]
  change |_ / V - _ / V| ≤ _
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_div,abs_of_pos v]
  exact add_le_add (div_le_div_of_nonneg_right f v.le) (div_le_div_of_nonneg_right g v.le)

end PressureDrift

#print axioms PressureDrift.disk_estimate
#print axioms PressureDrift.energy_cap
