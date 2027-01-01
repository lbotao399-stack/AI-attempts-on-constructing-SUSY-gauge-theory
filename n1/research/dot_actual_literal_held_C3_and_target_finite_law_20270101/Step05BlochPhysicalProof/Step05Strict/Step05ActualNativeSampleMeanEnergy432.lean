import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {X Y D:Type}[Fintype X][Fintype Y][Fintype D][Nonempty D]

theorem rawTopNativeSampleMeanEnergy432(s:D→Y→X)(hInj:∀d,Function.Injective (s d))(q:X→ℝ):
    ∑y:Y,((∑d:D,q (s d y))/(Fintype.card D:ℝ))^2≤∑x:X,(q x)^2:=by
  classical
  let h:ℝ:=Fintype.card D
  have hh:0<h:=by unfold h;positivity
  have hj(y:Y):((∑d:D,q (s d y))/h)^2≤(∑d:D,(q (s d y))^2)/h:=by
    let f:=fun d=>q (s d y)
    have hc:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset D) (fun _=>1) f
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hc
    change ((∑d:D,f d)/h)^2≤_
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hh)).2
    field_simp
    nlinarith
  have hd(d:D):∑y:Y,(q (s d y))^2≤∑x:X,(q x)^2:=by
    calc
      _=∑x∈Finset.univ.image (s d),(q x)^2:=by
        symm
        exact Finset.sum_image (fun _ _ _ _ he=>(hInj d) he)
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
  calc
    _≤∑y:Y,(∑d:D,(q (s d y))^2)/h:=Finset.sum_le_sum (fun y _=>hj y)
    _=(∑d:D,∑y:Y,(q (s d y))^2)/h:=by rw [←Finset.sum_div,Finset.sum_comm]
    _≤(∑d:D,∑x:X,(q x)^2)/h:=div_le_div_of_nonneg_right (Finset.sum_le_sum (fun d _=>hd d)) hh.le
    _=_:=by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; exact mul_div_cancel_left₀ _ hh.ne'

theorem rawTopNativeGaugeShiftEnergy432{I:Type}[Fintype I](e:I→X≃X)(q:X→ℝ):
    ∑i:I,∑x:X,(q x-q (e i x))^2≤4*(Fintype.card I:ℝ)*∑x:X,(q x)^2:=by
  have h(i:I):∑x:X,(q x-q (e i x))^2≤4*∑x:X,(q x)^2:=by
    calc
      _≤∑x:X,(2*(q x)^2+2*(q (e i x))^2):=Finset.sum_le_sum (fun x _=>by nlinarith [sq_nonneg (q x+q (e i x))])
      _=_:=by
        rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,(e i).sum_comp (fun x=>q x^2)]
        ring
  calc
    _≤∑i:I,4*∑x:X,(q x)^2:=Finset.sum_le_sum (fun i _=>h i)
    _=_:=by simp;ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSampleMeanEnergy432

#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeShiftEnergy432
