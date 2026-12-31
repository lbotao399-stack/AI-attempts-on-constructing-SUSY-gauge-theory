import ChargeLimit.AnomalyContract

/-! Factorization of the scale equation, as a distributional identity.
The constant solution is still allowed here. -/
noncomputable section
open Paper Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {i j k l : Fin 4}
variable {C : Form}

lemma hpoly (ht : Translations C) (hb : Boosts C) (hw : Wave C) :
    H (H C) = (2 : ℝ) • H C := by
  rw [H_apply (H C)]
  conv_rhs => rw [H_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ph,degree_three ht hb hw,map_sub,map_smul]
  module

theorem scale_equation (ht : Translations C) (hb : Boosts C) (hw : Wave C) :
    E (E C) + (14 : ℝ) • E C + (48 : ℝ) • C = 0 := by
  have hp := hpoly ht hb hw
  rw [he (translations_h ht),he ht,map_add,map_smul] at hp
  rw [show E (E C) = (2 : ℝ) • (E C + (8 : ℝ) • C) -
      (8 : ℝ) • (E C + (8 : ℝ) • C) - (8 : ℝ) • E C from
    eq_sub_iff_add_eq.mpr (eq_sub_iff_add_eq.mpr hp)]
  module

end ChargeLimit.Anomaly
