import StressReadings.Bumps

/-! Ordered products have compact support inside the tube. No conditions outside the tube are needed. -/
noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {k : ℕ}
theorem euclidean_continuous : Continuous (euclid (k := k)) := by
  refine continuous_pi fun j => continuous_pi fun μ => ?_
  by_cases h : μ = 0
  · simp only [euclid,h,if_true]; fun_prop
  · simp only [euclid,h,if_false]; fun_prop

theorem value_cont {F : Kernel k} (hf : DifferentiableOn ℂ F (tube k))
    {x : Points k} (hx : x ∈ cells k) : ContinuousAt (fun y => F (euclid y)) x :=
  (hf.continuousOn.continuousAt (tube_open.mem_nhds (cells_tube hx))).comp euclidean_continuous.continuousAt

def smear (F : Kernel k) (h : Fin k → Test) : ℂ :=
  ∫ y : Points k, F (euclid y) * ∏ j, h j (y j)

theorem euclidean_integrable {F : Kernel k} (hf : DifferentiableOn ℂ F (tube k))
    {h : Fin k → Test} (hh : TimeOrdered h) :
    Integrable fun y : Points k => F (euclid y) * ∏ j, h j (y j) := by
  let K : Set (Points k) := Set.pi univ fun j => tsupport (h j)
  have compact : IsCompact K := isCompact_univ_pi fun j => (hh.1 j).isCompact
  have support : MapsTo euclid K (tube k) := fun y hy =>
    euclid_mem fun i j hij => hh.2 i j hij _ (hy i trivial) _ (hy j trivial)
  refine (integrableOn_iff_integrable_of_support_subset (s := K) fun y hy j _ => ?_).mp ?_
  · refine subset_tsupport _ fun hz => hy ?_
    change F (euclid y) * ∏ j, h j (y j) = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, mul_zero]
  · have a := hf.continuousOn.comp euclidean_continuous.continuousOn support
    have b : Continuous fun y : Points k => ∏ j, h j (y j) :=
      continuous_finset_prod _ fun j _ => (h j).continuous.comp (continuous_apply j)
    exact (a.mul b.continuousOn).integrableOn_compact compact

theorem smear_sub {F G : Kernel k} (hf : DifferentiableOn ℂ F (tube k))
    (hg : DifferentiableOn ℂ G (tube k)) {h : Fin k → Test} (hh : TimeOrdered h) :
    smear (fun z => F z - G z) h = smear F h - smear G h := by
  unfold smear
  simp_rw [sub_mul]
  exact integral_sub (euclidean_integrable hf hh) (euclidean_integrable hg hh)

#print axioms StressReadings.euclidean_continuous
#print axioms StressReadings.value_cont
#print axioms StressReadings.smear
#print axioms StressReadings.euclidean_integrable
#print axioms StressReadings.smear_sub

end StressReadings
