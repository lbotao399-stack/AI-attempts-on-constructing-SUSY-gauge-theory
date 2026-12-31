import ChargeLimit.AnomalyPull
import ChargeLimit.AnomalyCommutator

/-! Relative coordinates and right-slot derivatives on a pairing. -/
noncomputable section
open Paper Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {i j k l : Fin 4}
variable {C : Form}

def D (i : Fin 4) := total (d i)
def P (i : Fin 4) := right (d i)
def M (i : Fin 4) := right (x i) - left (x i)

def Translations (C : Form) : Prop := ∀ i, D i C = 0
def boostField (i : Fin 4) := field i 3 + field 3 i
def Boosts (C : Form) : Prop := ∀ i, i ≠ 3 → total (boostField i) C = 0
def Wave (C : Form) : Prop := ∑ i, metric i • P i (P i C) = 0

lemma pp (i j : Fin 4) : P i * P j = P j * P i := by
  rw [P,P,right_mul,right_mul,dd]

lemma dp (i j : Fin 4) : D i * P j = P j * D i := by
  rw [D,total,LinearMap.add_apply,P,add_mul,mul_add,swap,right_mul,right_mul,dd]

lemma op_mul_sub (a b c : Operator) : a * (b - c) = a * b - a * c :=
  LinearMap.ext fun C => a.map_sub (b C) (c C)

lemma op_sub_mul (a b c : Operator) : (a - b) * c = a * c - b * c := rfl

lemma pm (i j : Fin 4) :
    P i * M j = M j * P i - if i = j then 1 else 0 := by
  rw [M,P,op_mul_sub,op_sub_mul,swap,right_mul,right_mul,dx,map_add]
  split <;> simp only [map_zero,right_one] <;> abel

lemma dm (i j : Fin 4) : D i * M j = M j * D i := by
  rw [D,total,LinearMap.add_apply,M,add_mul,mul_add,op_mul_sub,op_mul_sub,op_sub_mul,op_sub_mul,
    swap,swap,left_mul,left_mul,right_mul,right_mul,dx,map_add,map_add]
  split <;> simp only [map_zero,right_one,left_one] <;> abel

lemma mp (ht : Translations C) (i j : Fin 4) :
    M i (P j C) = total (field i j) C + if i = j then C + C else 0 := by
  have h : left (d j) C + right (d j) C = 0 := ht j
  have hr : right (d j) C = -left (d j) C := eq_neg_of_add_eq_zero_right h
  rw [M,P,LinearMap.sub_apply]
  conv_lhs =>
    rhs
    rw [hr,map_neg]
  rw [sub_neg_eq_add,← Module.End.mul_apply,← Module.End.mul_apply,
    left_mul,right_mul,dx,field,total,LinearMap.add_apply]
  by_cases hij : i = j
  · subst j
    simp only [↓reduceIte,map_add,left_one,right_one,LinearMap.add_apply,Module.End.one_apply]
    abel
  simp only [hij,Ne.symm hij,↓reduceIte,add_zero,LinearMap.add_apply]
  abel

end ChargeLimit.Anomaly
