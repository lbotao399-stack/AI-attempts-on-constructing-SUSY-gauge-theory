import D4Bridge.ShearOneParameter
import D4Bridge.ShearNilpotent

/-! A continuous one-parameter group conjugate to its double has a finite polynomial expansion. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hc : Continuous f) (hz : f 0 = 1) (hp : ∀ x y, f (x+y) = f x * f y)

include hc hz hp in
theorem orbit_scaling (s t : E) (e : ∀ x, s*f x*t = f (x+x)) :
    s*deriv f 0*t = (2:ℝ) • deriv f 0 := by
  have j := (orbit_differentiable hc hz hp 0).hasDerivAt
  have a := (j.const_mul s).mul_const t
  have b' : HasDerivAt (fun x => f (x+x)) (deriv f 0 + deriv f 0) 0 := by
    have h : HasDerivAt (fun x => f (x+x)) (deriv f 0 * f 0 + f 0 * deriv f 0) 0 := by
      simpa only [hp] using j.mul j
    simpa only [hz,one_mul,mul_one] using h
  simp_rw [e] at a
  rw [two_smul]
  exact a.unique b'

include hc hz hp in
theorem orbit_polynomial [FiniteDimensional ℝ E] (s t : E) (a : s*t = 1) (b : t*s = 1)
    (e : ∀ x, s*f x*t = f (x+x)) :
    ∃ (n : ℕ) (P : Fin n → E), ∀ x : ℝ, f x = ∑ i, x^i.val • P i := by
  obtain ⟨n,hn⟩ := dilation_nilpotent s t (deriv f 0) a b (orbit_scaling hc hz hp s t e)
  let g (i : ℕ) := ((i.factorial:ℝ)⁻¹) • (deriv f 0)^i
  refine ⟨n,fun i => g i.val,fun x => ?_⟩
  rw [shear_exponential hc hz hp,NormedSpace.exp_eq_tsum]
  dsimp only [g]
  rw [tsum_eq_sum (s := Finset.range n)]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_pow,smul_comm]
  · intro i hi
    have u := not_lt.mp (mt Finset.mem_range.mpr hi)
    rw [smul_pow,pow_eq_zero_of_le u hn,smul_zero,smul_zero]

#print axioms XuGap.NativeSchwartz.orbit_scaling
#print axioms XuGap.NativeSchwartz.orbit_polynomial
end XuGap.NativeSchwartz
