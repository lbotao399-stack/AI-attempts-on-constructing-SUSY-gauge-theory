import PressureDrift.Excess

/-! Convert the remainder to an integral on the original interval. The budget is used once, on the identity stretch. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

variable {G v : ℝ → ℝ} {M k δ : ℝ}

theorem allow_loss (F : CouplingFamily) (p : 0 < δ) (t : k ≤ 1)
    (b : Budget F.lo F.hi k M G) (g : ContinuousOn v F.I) :
    loss F.lo F.hi v ≤ (∫ x in F.I, rem δ (v x) (G x)) + δ*(volume.real F.I+M) := by
  have a : (∫ x in F.I, G x) ≤ M := by
    have u := b.bound F.lo F.hi le_rfl F.lt.le le_rfl _ (stretch_id t le_rfl le_rfl)
    rw [intervalIntegral.integral_of_le F.lt.le,← integral_Icc_eq_integral_Ioc] at u
    exact u
  have i : IntegrableOn (fun _ : ℝ => (1:ℝ)) F.I := continuousOn_const.integrableOn_Icc
  have j : IntegrableOn (fun x => 1+G x) F.I := i.add b.cont.integrableOn_Icc
  have c := rem_cont (δ := δ) b.cont g
  rw [loss,intervalIntegral.integral_of_le F.lt.le,← integral_Icc_eq_integral_Ioc]
  calc
    _ ≤ ∫ x in F.I, (rem δ (v x) (G x) + δ*(1+G x)) := by
      refine integral_mono_ae (clip_cont.comp_continuousOn g.neg).integrableOn_Icc
        (c.integrableOn_Icc.add (j.const_mul _)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact rem_le p (b.pos _ hx) _
    _ ≤ _ := by
      rw [integral_add c.integrableOn_Icc (j.const_mul _),integral_const_mul,
        integral_add i b.cont.integrableOn_Icc,setIntegral_const,smul_eq_mul,mul_one]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl a) p.le)

theorem loss_zero (size : PartitionSize S) (sign : EnergyNonneg S) (pd : 0 < d)
    {B : ℝ} (t : k ≤ 1) (m : 0 < M) {J : ℕ → ℕ → ℝ → ℝ}
    (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, Holds S d k M B i N (J i N)) :
    Vanishes (fun i N => loss F.lo F.hi (velocityAt S d i N)) := by
  intro ε p
  let δ := ε/2/(volume.real F.I+M)
  have q : 0 < volume.real F.I+M := by positivity
  have v : 0 < δ := div_pos (half_pos p) q
  filter_upwards [off size sign pd v h,h] with i o hi
  filter_upwards [o.eventually (gt_mem_nhds (half_pos p)),hi] with N u a
  have z := allow_loss F v t a.1 (slope_cont a.2.1.some)
  rw [show δ*(volume.real F.I+M) = ε/2 from div_mul_cancel₀ _ q.ne'] at z
  exact z.trans ((add_le_add u.le le_rfl).trans_eq (add_halves ε))

end PressureDrift

#print axioms PressureDrift.allow_loss
#print axioms PressureDrift.loss_zero
