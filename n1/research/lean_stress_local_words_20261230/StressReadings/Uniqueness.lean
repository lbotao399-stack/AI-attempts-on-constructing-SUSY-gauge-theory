import StressReadings.Center
import StressReadings.Rays

/-! Ordered, arbitrarily narrow tests in one window determine the entire tube function. -/
noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {k : ℕ}
open Complex

/-- Split in the Euclidean real form, including the time rotation. -/
def base (z : Config k) : Points k :=
  fun j => (WithLp.equiv 2 _).symm fun μ => if μ = 0 then (z j 0).im else (z j μ).re

def direction (z : Config k) : Points k :=
  fun j => (WithLp.equiv 2 _).symm fun μ => if μ = 0 then -(z j 0).re else (z j μ).im

theorem rotate (z : Config k) :
    euclid (base z) + I • euclid (direction z) = z := by
  funext j μ
  by_cases e : μ = 0
  · subst μ
    apply Complex.ext <;> simp [euclid, base, direction]
  · apply Complex.ext <;> simp [euclid, base, direction, e]

theorem base_mem {z : Config k} (hz : z ∈ tube k) : euclid (base z) ∈ tube k := by
  intro i j h
  have pos : 0 < (z j 0).im - (z i 0).im := (hz i j h).1
  simp only [euclid, base, WithLp.equiv_symm_pi_apply, Fin.succ_ne_zero, if_false, if_true,
    Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, zero_mul, add_zero]
  simpa using And.intro pos (pow_pos pos 2)

theorem extend_tube {F : Kernel k} (hf : DifferentiableOn ℂ F (tube k))
    (hz : ∀ x ∈ cells k, F (euclid x) = 0) : EqOn F 0 (tube k) := by
  intro z h
  change F z = 0
  have e : euclid (base z) + I • euclid (direction z) ∈ tube k := by rwa [rotate]
  have r := ray_zero hf (base_mem h) e
  rw [← rotate z]
  refine r ?_
  have t : Continuous (fun s : ℝ => euclid (base z) + (s : ℂ) • euclid (direction z)) := by
    fun_prop
  have m := t.continuousAt (x := 0) |>.eventually (tube_open.mem_nhds
    (show euclid (base z) + ((0:ℝ) : ℂ) • euclid (direction z) ∈ tube k by
      simpa using base_mem h))
  filter_upwards [m] with s hs
  change euclid (base z) + (s : ℂ) • euclid (direction z) ∈ tube k at hs
  rw [← euclid_line] at hs ⊢
  exact extend_cells hf hz _ hs

theorem ordered_congr {F G : Kernel k} (h : EqOn F G (tube k)) {f : Fin k → Test}
    (ho : TimeOrdered f) : smear F f = smear G f := by
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases p : ∏ j, f j (y j) = 0
  · rw [p, mul_zero, mul_zero]
  have hy (j) : y j ∈ tsupport (f j) :=
    subset_tsupport _ (Finset.prod_ne_zero_iff.mp p j (Finset.mem_univ j))
  rw [h (euclid_mem (fun a b l => ho.2 a b l _ (hy a) _ (hy b)))]

theorem window_iff {F G : Kernel k} (hf : DifferentiableOn ℂ F (tube k))
    (hg : DifferentiableOn ℂ G (tube k)) :
    EqOn F G (tube k) ↔
      ∀ x ∈ centers k, ∃ᶠ m in atTop, smear F (tests x m) = smear G (tests x m) := by
  constructor
  · exact fun h x hx => Frequently.of_forall fun m =>
      ordered_congr h (ordered ((centers_spec k).1 hx) m)
  intro agree
  have hd : DifferentiableOn ℂ (fun z => F z - G z) (tube k) := hf.sub hg
  refine fun z hz => sub_eq_zero.mp (extend_tube hd (fun x hx => at_cells hd ?_ hx) hz)
  intro y hy
  exact (agree y hy).mono fun m hm => by
    rw [smear_sub hf hg (ordered ((centers_spec k).1 hy) m), hm, sub_self]

#print axioms StressReadings.base
#print axioms StressReadings.direction
#print axioms StressReadings.rotate
#print axioms StressReadings.base_mem
#print axioms StressReadings.extend_tube
#print axioms StressReadings.ordered_congr
#print axioms StressReadings.window_iff

end StressReadings
