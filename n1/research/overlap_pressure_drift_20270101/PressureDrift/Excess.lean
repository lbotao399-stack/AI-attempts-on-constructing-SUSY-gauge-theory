import PressureDrift.Floors
import PressureDrift.Create

/-! Take the positive part after charging a small multiple of the analytic guard. For each period this remainder eventually vanishes at each interior point. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

def rem (δ v G : ℝ) := clip (clip (-v) - δ*(1+G))

theorem rem_le {δ G : ℝ} (p : 0 < δ) (g : 0 ≤ G) (v : ℝ) :
    clip (-v) ≤ rem δ v G + δ*(1+G) := by
  have t : 0 ≤ δ*(1+G) := by positivity
  apply sub_le_iff_le_add.mp
  unfold rem
  exact le_min (by linarith [clip_le_one (-v)]) (le_max_left ..)

theorem rem_cont {G v : ℝ → ℝ} {I : Set ℝ} {δ : ℝ} (g : ContinuousOn G I)
    (u : ContinuousOn v I) : ContinuousOn (fun x => rem δ (v x) (G x)) I :=
  clip_cont.comp_continuousOn ((clip_cont.comp_continuousOn u.neg).sub
    (continuousOn_const.mul (continuousOn_const.add g)))

theorem off (size : PartitionSize S) (sign : EnergyNonneg S) (pd : 0 < d)
    {k M B δ : ℝ} (pos : 0 < δ) {G : ℕ → ℕ → ℝ → ℝ}
    (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, Holds S d k M B i N (G i N)) :
    ∀ᶠ i in atTop, Tendsto
      (fun N => ∫ x in F.I, rem δ (velocityAt S d i N x) (G i N x)) atTop (𝓝 0) := by
  let T := 1/δ
  filter_upwards [h,local_sign (T := T) size sign pd pos] with i hi u
  let f (N : ℕ) (x : ℝ) := rem δ (velocityAt S d i N x) (G i N x)
  change Tendsto (fun N => ∫ x in Icc F.lo F.hi, f N x) _ _
  have m : ∀ᶠ N in atTop, AEStronglyMeasurable (f N) (volume.restrict (Icc F.lo F.hi)) := by
    filter_upwards [hi] with N w
    obtain ⟨b,l,_⟩ := w
    exact (rem_cont b.cont (slope_cont l.some)).aestronglyMeasurable measurableSet_Icc
  have a : ∀ᵐ x ∂volume.restrict (Icc F.lo F.hi),
      Tendsto (fun N => f N x) atTop (𝓝 0) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hi,u x hx] with N w bound
    have r := Ioo_subset_Icc_self hx
    have t := w.1.pos x r
    refine (clip_zero ?_).symm
    apply sub_nonpos.mpr
    by_cases q : G i N x ≤ T
    · have v : 0 < vol S d i := pow_pos (Energy.side_pos F.lo _) _
      have le := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left q v.le))
      obtain ⟨a,b⟩ := w.2.2 x r
      have j := bound (le.trans a) (le.trans b)
      apply le_trans (b := δ)
      · exact (min_le_right ..).trans (max_le j pos.le)
      · nlinarith
    · have z : 1 ≤ G i N x * δ := (div_le_iff₀ pos).mp (le_of_not_ge q)
      exact (clip_le_one _).trans (by linarith)
  have lim := tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0:ℝ))
    (fun _ => (1:ℝ)) m (Eventually.of_forall fun _ => .of_forall fun _ => clip_bound _)
    (integrable_const _) a
  simpa only [integral_zero] using lim

end PressureDrift

#print axioms PressureDrift.rem_le
#print axioms PressureDrift.rem_cont
#print axioms PressureDrift.off
