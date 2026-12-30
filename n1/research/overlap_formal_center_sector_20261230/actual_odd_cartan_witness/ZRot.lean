import ZRotDef

/-! The fundamental chord bound supplies a strict convolution witness
by splitting the rotation into two opposite half steps. -/
set_option autoImplicit false
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

theorem zrot_zero : zrot 0 = 1 := by
  apply group.mat_injective
  change fund (zrot 0) = fund 1
  rw [zrot_fund,fund_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem zrot_add (s t : ℝ) : zrot (s+t) = zrot s * zrot t := by
  apply group.mat_injective
  change fund (zrot (s+t)) = fund (zrot s * zrot t)
  rw [fund_mul,zrot_fund,zrot_fund,zrot_fund]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,F,Fin.sum_univ_succ,← Complex.exp_add] <;>
    congr 1 <;> ring

theorem zrot_neg (s : ℝ) : zrot (-s) = (zrot s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← zrot_add,neg_add_cancel,zrot_zero]

theorem zrot_pi : zrot Real.pi = central := by
  apply group.mat_injective
  change fund (zrot Real.pi) = fund central
  rw [zrot_fund,fund_central,neg_mul,Complex.exp_neg_pi_mul_I,Complex.exp_pi_mul_I]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem zrot_trace (s : ℝ) : (fund (zrot s)).trace.re = 2*Real.cos s := by
  rw [zrot_fund,Matrix.trace_fin_two]
  change (Complex.exp (-(s:ℂ)*Complex.I) + Complex.exp ((s:ℂ)*Complex.I)).re = _
  rw [← Complex.ofReal_neg,Complex.add_re,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_re,Real.cos_neg,two_mul]

theorem zrot_chord (s : ℝ) : ‖(1 : Op F) - fund (zrot s)‖ ≤ |s| := by
  apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [fund_norm_sq,zrot_trace,sq_abs]
  have hs : |Real.sin (s/2)| ≤ |s/2| := by
    simpa only [Real.norm_eq_abs,Real.sin_zero,sub_zero,one_mul] using
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ => (Real.hasDerivAt_sin x).hasDerivWithinAt)
        (fun x _ => show ‖Real.cos x‖ ≤ 1 by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one x)
        (Set.mem_univ (0 : ℝ)) (Set.mem_univ (s/2))
  have he := Real.sin_sq_eq_half_sub (s/2)
  rw [show 2*(s/2) = s by ring] at he
  linarith [sq_le_sq.mpr hs]

theorem zrot_witness (s : ℝ) (h : |s| < 1/120) : Witness (zrot s) := by
  have half : |s/2| < 1/240 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  refine ⟨zrot (s/2), (zrot_chord _).trans_lt half, ?_⟩
  rw [← zrot_neg,← zrot_add,show -s+s/2 = -(s/2) by ring]
  exact (zrot_chord _).trans_lt (by rw [abs_neg]; exact half)

#print axioms zrot_zero
#print axioms zrot_add
#print axioms zrot_neg
#print axioms zrot_pi
#print axioms zrot_trace
#print axioms zrot_chord
#print axioms zrot_witness
end Actual1655.EvenFlux
