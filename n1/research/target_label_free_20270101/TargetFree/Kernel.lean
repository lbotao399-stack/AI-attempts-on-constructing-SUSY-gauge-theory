import TargetFree.Maxwell
import TargetFree.Product

/-! Ordinary functions at separated arguments. A common scalar can include
the convention for Fourier transformation and the factor I in Paper.slash. -/

namespace TargetFree
open Matrix
noncomputable section
open Paper TargetReconstruction MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap

def displacement (z : Pair) : Axis → ℝ := fun i => z.1 i - z.2 i

theorem distinct {z : Pair} (hz : z.2 3 < z.1 3) : displacement z ≠ 0 := by
  intro e
  exact (sub_pos.mpr hz).ne' (congrFun e 3)

theorem radius_cont : Continuous fun z => sqr (displacement z) := by
  unfold sqr displacement
  fun_prop

def coefficient (σ : ℂ) (x : Axis → ℝ) := σ / (sqr x : ℂ)^2

theorem coefficient_ne {σ : ℂ} (hs : σ ≠ 0) {x : Axis → ℝ} (hx : x ≠ 0) :
    coefficient σ x ≠ 0 := div_ne_zero hs (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (sqr_pos hx).ne'))

def kernel (σ : ℂ) (z : Pair) := point (displacement z) (coefficient σ (displacement z))

theorem kernel_unit {σ : ℂ} (hs : σ ≠ 0) {z : Pair} (hz : z.2 3 < z.1 3) :
    IsUnit (kernel σ z) := point_unit (distinct hz) (coefficient_ne hs (distinct hz))

theorem spin_cont (σ : ℂ) (i j : Axis) (z : Pair) (hz : z.2 3 < z.1 3) :
    ContinuousAt (fun t => spin (displacement t) (coefficient σ (displacement t)) i j) z := by
  have h := Complex.ofReal_ne_zero.mpr (sqr_pos (distinct hz)).ne'
  simp only [spin,coefficient,Matrix.smul_apply,smul_eq_mul]
  apply ContinuousAt.mul
  · exact continuousAt_const.div ((Complex.continuous_ofReal.comp radius_cont).continuousAt.pow 2)
      (pow_ne_zero _ h)
  · simp only [Matrix.mul_apply,slash,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,displacement]
    fun_prop

theorem refl_cont (i j : Axis) (z : Pair) (hz : z.2 3 < z.1 3) :
    ContinuousAt (fun t => reflect (displacement t) i j) z := by
  have h := Complex.ofReal_ne_zero.mpr (sqr_pos (distinct hz)).ne'
  simp only [reflect, Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,proj,of_apply]
  apply ContinuousAt.sub continuousAt_const
  apply ContinuousAt.mul continuousAt_const
  apply ContinuousAt.div _ (Complex.continuous_ofReal.comp radius_cont).continuousAt h
  unfold displacement
  fun_prop

theorem curl_cont (c : ℝ) (i j : Plane) (z : Pair) (hz : z.2 3 < z.1 3) :
    ContinuousAt (fun t => curl c (displacement t) i j) z := by
  have h := Complex.ofReal_ne_zero.mpr (sqr_pos (distinct hz)).ne'
  let K (t : Pair) := 4 * (c : ℂ) / (sqr (displacement t) : ℂ)^2 *
    compound (reflect (displacement t)) i j
  have a : ContinuousAt K z := by
    apply ContinuousAt.mul
    · exact continuousAt_const.div ((Complex.continuous_ofReal.comp radius_cont).continuousAt.pow 2)
        (pow_ne_zero _ h)
    · exact ((refl_cont _ _ z hz).mul (refl_cont _ _ z hz)).sub
        ((refl_cont _ _ z hz).mul (refl_cont _ _ z hz))
  apply a.congr
  have u : ∀ᶠ t : Pair in 𝓝 z, t.2 3 < t.1 3 :=
    (isOpen_lt (by fun_prop : Continuous fun t : Pair => t.2 3)
      (by fun_prop : Continuous fun t : Pair => t.1 3)).mem_nhds hz
  filter_upwards [u] with t ht
  rw [curl_eq (distinct ht)]
  rfl

end
end TargetFree

#print axioms TargetFree.displacement
#print axioms TargetFree.distinct
#print axioms TargetFree.radius_cont
#print axioms TargetFree.coefficient
#print axioms TargetFree.coefficient_ne
#print axioms TargetFree.kernel
#print axioms TargetFree.kernel_unit
#print axioms TargetFree.spin_cont
#print axioms TargetFree.refl_cont
#print axioms TargetFree.curl_cont
