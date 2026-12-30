import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Original §8.7 normalized complete pair frame Hessian.
Exact flat scalar identity on the mean-zero patch, and actual
two-endpoint pair incidence for the scaled p-Hessian perturbation.
No independent dimension-dependent p-loss is introduced. -/
namespace XuGap.ActualFrameHessianPrice851
open scoped BigOperators
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def flatPairEnergy (a:I→Fin 3→ℝ):ℝ :=
  (2*(Fintype.card I:ℝ)^2)⁻¹ * ∑ x:I,∑ y:I,∑ k:Fin 3,(a x k-a y k)^2

omit [Nonempty I] [DecidableEq I] in theorem flatPairSum (a:I→ℝ):
    (∑ x:I,∑ y:I,(a x-a y)^2)=
      2*(Fintype.card I:ℝ)*(∑ x,a x^2)-2*(∑ x,a x)^2:=by
  calc
    _=∑ x:I,∑ y:I,(a x^2+a y^2-2*a x*a y):=by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _=∑ x:I,((Fintype.card I:ℝ)*a x^2+(∑ y:I,a y^2)-2*a x*(∑ y:I,a y)):=by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
      simp [nsmul_eq_mul]
    _=_:=by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
      simp [nsmul_eq_mul,←Finset.sum_mul]
      rw [←Finset.mul_sum]
      ring

omit [DecidableEq I] in theorem flatPairMeanZero (a:I→Fin 3→ℝ)(hz:∀k,∑ x:I,a x k=0):
    flatPairEnergy a=(Fintype.card I:ℝ)⁻¹*∑ x:I,∑k:Fin 3,a x k^2:=by
  have hp:(Fintype.card I:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  unfold flatPairEnergy
  have hsum:(∑ x:I,∑ y:I,∑ k:Fin 3,(a x k-a y k)^2)=
      ∑ k:Fin 3,∑ x:I,∑ y:I,(a x k-a y k)^2:=by
    calc
      _=∑ x:I,∑ k:Fin 3,∑ y:I,(a x k-a y k)^2:=by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_comm]
      _=_:=by rw [Finset.sum_comm]
  rw [hsum]
  simp_rw [flatPairSum,hz,zero_pow (by norm_num : 2≠0),mul_zero,sub_zero,←Finset.mul_sum]
  rw [Finset.sum_comm]
  field_simp

abbrev Slot (I:Type):=I×Fin 3

def meanZeroProjector (p q:Slot I):ℝ:=
  if p.2=q.2 then (if p.1=q.1 then 1 else 0)-(Fintype.card I:ℝ)⁻¹ else 0

theorem projectorRow (u:Slot I):
    ∑ v:Slot I,|meanZeroProjector u v|≤2:=by
  have hp:0<(Fintype.card I:ℝ):=by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_prod_type]
  calc
    _≤∑ v:I,∑ k:Fin 3,if u.2=k then (if u.1=v then 1 else 0)+(Fintype.card I:ℝ)⁻¹ else 0:=by
      apply Finset.sum_le_sum
      intro v _
      apply Finset.sum_le_sum
      intro k _
      unfold meanZeroProjector
      by_cases h:u.2=k
      · simp only [h,if_true]
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by split_ifs <;> norm_num),abs_of_nonneg (inv_nonneg.mpr hp.le)])
      · simp [h]
    _=2:=by
      simp_rw [Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      norm_num [hp.ne']

def pairError (P:I→I→Slot I→Slot I→ℝ)(u v:Slot I):ℝ:=
  ((Fintype.card I:ℝ)^2)⁻¹*∑ x:I,∑ y:I,P x y u v

theorem pairErrorRow (P:I→I→Slot I→Slot I→ℝ)(C:ℝ)(hC:0≤C)
    (hrow:∀x y u,∑v:Slot I,|P x y u v|≤C)
    (hsupp:∀x y u v,u.1≠x→u.1≠y→P x y u v=0)(u:Slot I):
    ∑v:Slot I,|pairError P u v|≤2*C/(Fintype.card I:ℝ):=by
  let p:ℝ:=Fintype.card I
  have hp:0<p:=by dsimp [p]; exact_mod_cast Fintype.card_pos
  have hterm(x y:I): (∑ v:Slot I,|P x y u v|)≤
      (if u.1=x then C else 0)+(if u.1=y then C else 0):=by
    by_cases hx:u.1=x <;> by_cases hy:u.1=y
    · rw [if_pos hx,if_pos hy]
      exact (hrow _ _ _).trans (by linarith)
    · simpa only [if_pos hx,if_neg hy,add_zero] using hrow x y u
    · simpa only [if_neg hx,if_pos hy,zero_add] using hrow x y u
    · simp only [if_neg hx,if_neg hy,add_zero,hsupp _ _ _ _ hx hy,abs_zero,Finset.sum_const_zero,le_refl]
  calc
    _≤∑ v:Slot I,(p^2)⁻¹*(∑ x:I,∑ y:I,|P x y u v|):=by
      apply Finset.sum_le_sum
      intro v _
      unfold pairError
      rw [abs_mul,abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1 : |∑ x:I,∑ y:I,P x y u v|≤∑ x:I,|∑ y:I,P x y u v|:=by
        simpa only [Real.norm_eq_abs] using (norm_sum_le Finset.univ (fun x:I=>∑ y:I,P x y u v))
      refine h1.trans (Finset.sum_le_sum ?_)
      intro x _
      simpa only [Real.norm_eq_abs] using (norm_sum_le Finset.univ (fun y:I=>P x y u v))
    _=(p^2)⁻¹*∑ x:I,∑ y:I,∑ v:Slot I,|P x y u v|:=by
      rw [←Finset.mul_sum,Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _≤(p^2)⁻¹*∑ x:I,∑ y:I,((if u.1=x then C else 0)+(if u.1=y then C else 0)):=by
      gcongr
      exact hterm _ _
    _=2*C/p:=by
      simp_rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      rw [←Finset.mul_sum]
      simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
      dsimp [p]
      field_simp [hp.ne']
      ring

end
end XuGap.ActualFrameHessianPrice851
#print axioms XuGap.ActualFrameHessianPrice851.flatPairMeanZero
#print axioms XuGap.ActualFrameHessianPrice851.projectorRow
#print axioms XuGap.ActualFrameHessianPrice851.pairErrorRow
