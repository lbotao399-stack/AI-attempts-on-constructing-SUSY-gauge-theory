import ChargeLimit.AnomalyRelative

/-! The relative Euler operator and translation invariance. -/
noncomputable section
open Paper Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {i j k l : Fin 4}
variable {C : Form}

def H : Operator := ∑ i, M i * P i
def radial : EndTest := ∑ i, field i i
def E : Operator := total radial

lemma H_apply (C : Form) : H C = ∑ i, M i (P i C) := by
  simp only [H,LinearMap.sum_apply,Module.End.mul_apply]

lemma pm_apply (i j : Fin 4) (C : Form) :
    P i (M j C) = M j (P i C) - if i = j then C else 0 := by
  rw [← Module.End.mul_apply,pm,LinearMap.sub_apply,Module.End.mul_apply]
  split <;> rfl

lemma pp_apply (i j : Fin 4) (C : Form) : P i (P j C) = P j (P i C) := by
  rw [← Module.End.mul_apply,pp,Module.End.mul_apply]

lemma ph (j : Fin 4) (C : Form) : P j (H C) = H (P j C) - P j C := by
  simp only [H_apply,map_sum,pm_apply,pp_apply j,Finset.sum_sub_distrib]
  simp

lemma translations_h (ht : Translations C) : Translations (H C) := by
  intro j
  rw [H_apply,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Module.End.mul_apply,dm,Module.End.mul_apply,← Module.End.mul_apply (D j),
    dp,Module.End.mul_apply,ht,map_zero,map_zero]

lemma he (ht : Translations C) : H C = E C + (8 : ℝ) • C := by
  simp only [E,radial,map_sum,LinearMap.sum_apply,H_apply,mp ht,↓reduceIte,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  module

end ChargeLimit.Anomaly
