import XuGap.OperatorLocality
import XuGap.SpinCharge
noncomputable section
open Set
namespace XuGap
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R : UnitResolution H} (F : ContinuumFields R ι)
def wardParitySpan (O : Set Momentum) (p : Bool) : Submodule ℂ (Module.End ℂ R.smooth) :=
  Submodule.span ℂ {A | ∃ (i:ι) (f:SpaceTest), HasCompactSupport (⇑f:Momentum→ℂ) ∧
    tsupport f⊆O ∧ F.parity i=p ∧ A=(F.smear i f).act}
theorem actualSmear_parity_conjugate (i : ι) (f : SpaceTest) :
    F.grade.core*(F.smear i f).act*F.grade.core =
      if F.parity i then -(F.smear i f).act else (F.smear i f).act := by
  have h : (F.smear i f).act*F.grade.core =
      if F.parity i then -(F.grade.core*(F.smear i f).act)
      else F.grade.core*(F.smear i f).act := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hh := F.odd_even i f x
    generalize hp : F.parity i = b at hh ⊢
    cases b <;> simpa [Grading.output,Grading.core] using hh
  rw [mul_assoc,h]
  generalize hb : F.parity i = b
  cases b
  · simp [← mul_assoc,F.grade.involutive]
  · simp only [if_true]
    apply LinearMap.ext
    intro x
    change F.grade.core (-(F.grade.core ((F.smear i f).act x)))= -((F.smear i f).act x)
    rw [map_neg]
    exact congrArg Neg.neg (LinearMap.congr_fun F.grade.involutive ((F.smear i f).act x))

theorem actualWard_variation_conjugate (z : ℂ) (i : ι) (f : SpaceTest) :
    F.grade.core*gradedDiff (F.susy.spin z) (F.smear i f).act (F.parity i)*F.grade.core =
      if !F.parity i then -(gradedDiff (F.susy.spin z) (F.smear i f).act (F.parity i))
      else gradedDiff (F.susy.spin z) (F.smear i f).act (F.parity i) := by
  let g:=F.grade.core
  let Q:=F.susy.spin z
  let A:=(F.smear i f).act
  have gg : g*g=1 := F.grade.involutive
  have hQ : Q*g=-(g*Q) := F.susy.spin_odd z F.oddQ F.oddBar
  have hQc : g*Q*g=-Q := by
    rw [mul_assoc,hQ]
    apply LinearMap.ext
    intro x
    change g (-(g (Q x)))= -(Q x)
    rw [map_neg]
    exact congrArg Neg.neg (LinearMap.congr_fun gg (Q x))
  have hA := actualSmear_parity_conjugate F i f
  change g*A*g = if F.parity i then -A else A at hA
  have hmul (U V : Module.End ℂ R.smooth) : g*(U*V)*g=(g*U*g)*(g*V*g) := by
    calc
      _ = g*U*(g*g)*V*g := by rw [gg,mul_one]; simp [mul_assoc]
      _ = _ := by simp [mul_assoc]
  change g*gradedDiff Q A (F.parity i)*g=if !F.parity i then -(gradedDiff Q A (F.parity i)) else gradedDiff Q A (F.parity i)
  generalize hb : F.parity i = b at hA ⊢
  cases b
  · simp only [Bool.false_eq_true,if_false,Bool.not_false,if_true,gradedDiff,oddDiff,
      mul_sub,sub_mul,hmul,hA,hQc,neg_sub]
    apply LinearMap.ext
    intro x
    simp only [Module.End.mul_apply,LinearMap.sub_apply,LinearMap.neg_apply,map_neg]
    abel
  · simp only [if_true,Bool.not_true,Bool.false_eq_true,if_false,gradedDiff,mul_add,
      add_mul,hmul,hA,hQc]
    apply LinearMap.ext
    intro x
    simp only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.neg_apply,map_neg,neg_neg]

theorem WardLocality.paritySpan (w : WardLocality F) (z : ℂ) (O : Set Momentum)
    (i : ι) (f : SpaceTest) (hf : HasCompactSupport (⇑f:Momentum→ℂ)) (hs : tsupport f⊆O) :
    gradedDiff (F.susy.spin z) (F.smear i f).act (F.parity i) ∈ wardParitySpan F O (!F.parity i) := by
  let g:=F.grade.core
  let A:=gradedDiff (F.susy.spin z) (F.smear i f).act (F.parity i)
  let p:=!F.parity i
  let L:=wardParitySpan F O p
  let T : Module.End ℂ R.smooth → Module.End ℂ R.smooth :=
    fun B=>B+(if p then -(g*B*g) else g*B*g)
  have hT (B : Module.End ℂ R.smooth) (hB : B∈Submodule.span ℂ (CoreField.act '' F.fields O)) :
      T B∈L := by
    induction hB using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨C,⟨j,k,hk,hks,rfl⟩,rfl⟩:=hB
      have hC:=actualSmear_parity_conjugate F j k
      change g*(F.smear j k).act*g=_ at hC
      change (F.smear j k).act+(if p then -(g*(F.smear j k).act*g) else g*(F.smear j k).act*g)∈L
      rw [hC]
      by_cases hp : F.parity j=p
      · have hmem : (F.smear j k).act∈L := Submodule.subset_span ⟨j,k,hk,hks,hp,rfl⟩
        rw [hp]
        cases p <;> simp only [Bool.false_eq_true,if_false,if_true,neg_neg] <;>
          exact Submodule.add_mem _ hmem hmem
      · cases hp' : F.parity j <;> cases hp'' : p <;> simp_all
    | zero => simp [T]
    | add B C _ _ hB hC =>
      have hEq : T (B+C)=T B+T C := by cases hp:p <;> simp [T,hp,mul_add,add_mul,neg_add] <;> abel
      rw [hEq]; exact Submodule.add_mem _ hB hC
    | smul c B _ hB =>
      have hEq : T (c • B)=c • T B := by
        cases hp:p <;> simp [T,hp,mul_smul_comm,smul_mul_assoc,smul_add,smul_neg]
      rw [hEq]; exact Submodule.smul_mem _ c hB
  have hx := hT A (w z O i f hf hs)
  have hc := actualWard_variation_conjugate F z i f
  change g*A*g=if p then -A else A at hc
  change A+(if p then -(g*A*g) else g*A*g)∈L at hx
  rw [hc] at hx
  have hs' : A+A∈L := by cases hp:p <;> simpa [hp] using hx
  have hhalf:=Submodule.smul_mem L (1/2:ℂ) hs'
  rw [smul_add,← add_smul] at hhalf
  norm_num at hhalf
  exact hhalf
#print axioms XuGap.actualSmear_parity_conjugate
#print axioms XuGap.actualWard_variation_conjugate
#print axioms XuGap.WardLocality.paritySpan
end XuGap
