import ChargeLimit.AnomalyRelative

/-! Infinitesimal spatial rotations follow from boost commutators.
The relative-coordinate Ward identities are Minkowskian. -/
noncomputable section
open Paper Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {i j k l : Fin 4}
variable {C : Form}

lemma boost_bracket (hi : i ≠ 3) (hj : j ≠ 3) (hij : i ≠ j) :
    boostField i * boostField j - boostField j * boostField i =
      field i j - field j i := by
  have aux (a b c d : EndTest) :
      (a + b) * (c + d) - (c + d) * (a + b) =
      (a*c-c*a)+(a*d-d*a)+(b*c-c*b)+(b*d-d*b) := by noncomm_ring
  rw [boostField,boostField,aux,bracket,bracket,bracket,bracket]
  simp [hi,hj,hij,Ne.symm hi,Ne.symm hj,Ne.symm hij,sub_eq_add_neg]

lemma rotations (hb : Boosts C) (hi : i ≠ 3) (hj : j ≠ 3) :
    total (field i j) C = total (field j i) C := by
  by_cases hij : i = j
  · rw [hij]
  have h := total_lie (boostField j) (boostField i)
  rw [boost_bracket hi hj hij,map_sub] at h
  apply sub_eq_zero.mp
  rw [← LinearMap.sub_apply,← h,LinearMap.sub_apply,Module.End.mul_apply,
    Module.End.mul_apply,hb i hi,hb j hj,map_zero,map_zero,sub_zero]

lemma symmetry (hb : Boosts C) (i j : Fin 4) :
    metric j • total (field i j) C = metric i • total (field j i) C := by
  by_cases hi : i = 3
  · subst i
    by_cases hj : j = 3
    · rw [hj]
    have h := hb j hj
    rw [boostField,map_add,LinearMap.add_apply] at h
    simp [metric,hj,eq_neg_of_add_eq_zero_right h]
  by_cases hj : j = 3
  · subst j
    have h := hb i hi
    rw [boostField,map_add,LinearMap.add_apply] at h
    simp only [metric,hi,↓reduceIte,eq_neg_of_add_eq_zero_left h]
    module
  simp only [metric,hi,hj,↓reduceIte,rotations hb hi hj]

lemma orbital (ht : Translations C) (hb : Boosts C) (i j : Fin 4) :
    metric j • M i (P j C) = metric i • M j (P i C) := by
  by_cases h : i = j
  · rw [h]
  rw [mp ht,mp ht,if_neg h,if_neg (Ne.symm h),add_zero,add_zero,symmetry hb]

end ChargeLimit.Anomaly
