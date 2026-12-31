import ChargeLimit.AnomalyOrbital
import ChargeLimit.AnomalyRadial

/-! Contract the differential of the orbital relation. This proof
does not divide distributions by the Minkowski squared radius. -/
noncomputable section
open Paper Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {i j k l : Fin 4}
variable {C : Form}

lemma orbital_d (ht : Translations C) (hb : Boosts C) (i j : Fin 4) :
    metric j • (M i (P i (P j C)) - P j C) =
      M j (metric i • P i (P i C)) -
        if i = j then metric i • P i C else 0 := by
  have h := congrArg (P i) (orbital ht hb i j)
  simp only [map_smul,pm_apply,↓reduceIte] at h
  rw [h,smul_sub,map_smul]
  split <;> simp

lemma contract (ht : Translations C) (hb : Boosts C) (hw : Wave C) (j : Fin 4) :
    metric j • (H (P j C) - (4 : ℕ) • P j C) = -(metric j • P j C) := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => orbital_d ht hb i j
  rw [← Finset.smul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib,← map_sum (M j),hw,map_zero,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,← H_apply] at h
  simpa only [Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,zero_sub] using h

lemma degree_three (ht : Translations C) (hb : Boosts C) (hw : Wave C) (j : Fin 4) :
    H (P j C) = (3 : ℝ) • P j C := by
  have h := contract ht hb hw j
  erw [← smul_neg] at h
  have hm : metric j ≠ 0 := by unfold metric; split <;> norm_num
  have heq := (smul_right_injective _ hm) h
  rw [sub_eq_iff_eq_add.mp heq]
  module

end ChargeLimit.Anomaly
