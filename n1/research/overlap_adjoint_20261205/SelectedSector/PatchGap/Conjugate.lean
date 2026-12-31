import PatchGap.Orthogonal

/-! Return a matrix derivative to the color coordinates of its actual initial vertex by cyclicity of the two-dimensional trace. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualU1GaugeAdmissionU01 Matrix

def wrap (g h : SU2) (M : Mat2) := fundamental g * M * star (fundamental h)

theorem wrap_mul (g h k : SU2) (M N : Mat2) :
    wrap g h M * wrap h k N = wrap g k (M*N) := by
  simp only [wrap,mul_assoc]
  rw [← mul_assoc (star (fundamental h)) (fundamental h),fund_unitaryL,one_mul]

theorem wrap_add (g h : SU2) (M N : Mat2) :
    wrap g h M + wrap g h N = wrap g h (M+N) := by
  rw [wrap,wrap,wrap,mul_add,add_mul]

theorem wrap_star (g h : SU2) (M : Mat2) :
    star (wrap g h M) = wrap h g (star M) := by
  simp [wrap,star_mul,mul_assoc]

theorem wrap_read (g : SU2) (M : Mat2) (c : Fin 3) :
    coord c (wrap g g M) = ∑ j, rot g c j * coord j M := by
  have a := adjoint_expand g⁻¹ c
  rw [fund_inv,star_star] at a
  change star (fundamental g)*colorBasis c*fundamental g =
    ∑ i, (rot g⁻¹ i c:ℂ) • colorBasis i at a
  rw [rot_inv] at a
  change colorCoeff (wrap g g M) c = ∑ j, rot g c j * colorCoeff M j
  unfold colorCoeff traceReal wrap
  rw [← mul_assoc,Matrix.trace_mul_comm _ (star (fundamental g))]
  simp only [← mul_assoc]
  rw [a,Finset.sum_mul,Matrix.trace_sum,Complex.re_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc,Matrix.trace_smul,smul_eq_mul,Matrix.transpose_apply,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.wrap
#print axioms XuGap.PatchGap.wrap_mul
#print axioms XuGap.PatchGap.wrap_add
#print axioms XuGap.PatchGap.wrap_star
#print axioms XuGap.PatchGap.wrap_read
