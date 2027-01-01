import TargetEnclosingTest.Jets

/-! Dilation of the four-dimensional potential costs two powers. A derivative in any direction gives back one. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
theorem Scaled.derivative {r : ℝ} {b : ℂ} {f g : Tst}
    (h : Scaled r b f g) (i : I4) : Scaled r (b / r) (d i f) (d i g) := by
  let L : E4 →L[ℝ] E4 := r⁻¹ • ContinuousLinearMap.id ℝ E4
  intro y
  have e : ⇑f = b • (⇑g ∘ L) := funext h
  have t := ((g.hasFDerivAt (L y)).comp y L.hasFDerivAt).const_smul b
  rw [d_apply,d_apply,e,t.fderiv]
  change b * (fderiv ℝ g (r⁻¹ • y) (r⁻¹ • TargetEnclosingTest.e i)) = _
  rw [map_smul,Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_assoc]

theorem Scaled.list {r : ℝ} {f g : Tst}
    (h : Scaled r 1 f g) (t : List I4) :
    Scaled r ((r:ℂ)⁻¹ ^ t.length) (jet t f) (jet t g) := by
  induction t with
  | nil => simpa only [jet,List.length_nil,pow_zero] using h
  | cons i t l =>
    rw [jet,jet,List.length_cons,pow_succ,← div_eq_mul_inv]
    exact l.derivative i

variable {J : Type*} [Fintype J] (A : Finset J) (x : J → E4)
  {r : ℝ} (p : 0 < r) (a : I4 → ℂ)

theorem scaled_potential (j : I4) :
    Scaled r ((r:ℂ)^2) (potential A x p a j)
      (potential A (r⁻¹ • x) zero_lt_one a j) := by
  intro y
  rw [potential_apply,potential_apply]
  have hr : (r:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  simp only [parabola,factor,smul_apply,smul_eq_mul,Complex.ofRealCLM_apply,
    Complex.ofReal_pow,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,
    Complex.ofReal_mul,Complex.ofReal_inv,shape,inv_one,one_smul]
  field_simp

theorem scaled_curl (i j : I4) :
    Scaled r r (curl (potential A x p a) i j)
      (curl (potential A (r⁻¹ • x) zero_lt_one a) i j) := by
  have v := ((scaled_potential A x p a j).derivative i).sub
    ((scaled_potential A x p a i).derivative j)
  have hr : (r:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rwa [show (r:ℂ)^2/r=r by field_simp] at v

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.Scaled.derivative
#print axioms TargetEnclosingTest.Scaled.list
#print axioms TargetEnclosingTest.scaled_potential
#print axioms TargetEnclosingTest.scaled_curl
