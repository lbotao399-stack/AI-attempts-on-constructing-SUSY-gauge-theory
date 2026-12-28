import Mathlib
namespace XuGap.ActualNativePairSlots
noncomputable section
open scoped BigOperators
variable {I:Type*} [Fintype I]

theorem l1_l2_counting (u:I→ℂ) :
    (∑ x:I,‖u x‖)≤Real.sqrt (Fintype.card I:ℝ)*Real.sqrt (∑ x:I,‖u x‖^2) := by
  have hh:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _:I=>(1:ℝ)) (fun x:I=>‖u x‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)]
  exact hh

/-- Exactly two independent measured roots and one replaced missing
column. Normalized Haar/color transport may be included in the bounded
actual coefficient a; all remaining three slots cost sup bounds. -/
theorem two_root_one_slot (a:I→I→ℂ) (u v w z:I→ℂ) (shift:I→I)
    (hshift:Function.Bijective shift) (A s:ℝ) (hA:0≤A) (hs:0≤s)
    (ha:∀ x y,‖a x y‖≤A) (hv:∀ x,‖v x‖≤s) (hw:∀ y,‖w y‖≤s) (hz:∀ y,‖z y‖≤s) :
    ‖∑ x:I,∑ y:I,a x y*u (shift x)*v x*w y*z y‖ ≤
      A*s^3*(Fintype.card I:ℝ)*Real.sqrt (Fintype.card I:ℝ)*Real.sqrt (∑ x:I,‖u x‖^2) := by
  have hp (x y:I) : ‖a x y*u (shift x)*v x*w y*z y‖≤A*s^3*‖u (shift x)‖ := by
    simp only [norm_mul]
    calc
      _≤A*‖u (shift x)‖*s*s*s:=by
        gcongr
        · exact ha x y
        · exact hv x
        · exact hw y
        · exact hz y
      _=_:=by ring
  have hsum : (∑ x:I,‖u (shift x)‖)=∑ x:I,‖u x‖ :=
    Fintype.sum_equiv (Equiv.ofBijective shift hshift) _ _ (fun _=>rfl)
  calc
    _≤∑ x:I,∑ y:I,‖a x y*u (shift x)*v x*w y*z y‖:=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _=>norm_sum_le _ _))
    _≤∑ x:I,∑ y:I,A*s^3*‖u (shift x)‖:=Finset.sum_le_sum fun x _=>Finset.sum_le_sum fun y _=>hp x y
    _=A*s^3*(Fintype.card I:ℝ)*(∑ x:I,‖u x‖):=by
      simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,←Finset.mul_sum,hsum]
      ring
    _≤_:=by
      rw [mul_assoc (A*s^3*(Fintype.card I:ℝ))]
      exact mul_le_mul_of_nonneg_left (l1_l2_counting u) (by positivity)

#print axioms l1_l2_counting
#print axioms two_root_one_slot
end
end XuGap.ActualNativePairSlots
