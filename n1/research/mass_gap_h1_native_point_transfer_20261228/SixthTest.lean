import D4Bridge.SixthRing

/-! The sixth derivatives act on the original Schwartz test. The norm
estimate has a single transfer profile at every large scale. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {A : Momentum → Y} {E : ℝ} (T : TransferBand E A)

theorem ring_six (a : RegularBand A) (f : SpaceTest) {s : ℝ} (hs : 0 < s) :
    (s:ℂ)^6 • onRing T f centerRing.test s =
      ∑ j, onRing T (sixTest j f) dividedRing.test s := by
  have t := tendsto_finset_sum Finset.univ
    (fun j _ => ring_limit T a (sixTest j f) dividedRing.test s)
  refine tendsto_nhds_unique
    ((ring_limit T a f centerRing.test s).const_smul ((s:ℂ)^6)) (t.congr' ?_)
  filter_upwards with n
  simp only [FiniteWaves.eval,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_smul,divided_rescale f _ hs,smul_smul]

def sixMass (f : SpaceTest) : ℝ := ∑ j, ∫ x, ‖sixTest j f x‖

theorem six_nonneg (f : SpaceTest) : 0 ≤ sixMass f := by
  unfold sixMass
  exact Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => norm_nonneg _))

theorem six_cost (a : RegularBand A) (f : SpaceTest) {s : ℝ} (hs : 0 < s) :
    s^6 * ‖onRing T f centerRing.test s‖ ≤
      sixMass f * ‖shellRead dividedRing.test s A‖ := by
  have h := norm_sum_le Finset.univ (fun j => onRing T (sixTest j f) dividedRing.test s)
  rw [← ring_six T a f hs,norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hs.le] at h
  unfold sixMass
  rw [Finset.sum_mul]
  exact h.trans (Finset.sum_le_sum (fun j _ => ring_cost T (sixTest j f) dividedRing.test s))

#print axioms XuGap.NativeSchwartz.ring_six
#print axioms XuGap.NativeSchwartz.sixMass
#print axioms XuGap.NativeSchwartz.six_nonneg
#print axioms XuGap.NativeSchwartz.six_cost
end XuGap.NativeSchwartz
