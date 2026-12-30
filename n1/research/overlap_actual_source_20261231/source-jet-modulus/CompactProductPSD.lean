import CompactConnectedReceiver
import TargetReflectionInvolution

/-! Reflection and strict-half product correction on the compact physical
carrier only. No equality of S' with the artificial coefficient extension
outside compact words is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step17Prep.Jet
open Step18.Canonical Step17Prep.Product Step17Prep.Subset Step17Prep.Exponent Step17Prep.Log
open Step17Prep.TranslationAverage Filter YM.Analysis
open scoped Topology SchwartzMap BigOperators InnerProductSpace Matrix

theorem compactWord_append (u v : List Letter) :
    compactWord (u++v) ↔ compactWord u ∧ compactWord v := by
  unfold compactWord
  simp only [List.mem_append,or_imp,forall_and]

theorem compact_reflected_forward (axis : Fin 4) (u : ℝ) (f : JointTest 1)
    (hf : HasCompactSupport (f : Configuration 1→ℂ)) :
    HasCompactSupport (reflectedTest axis u f : Configuration 1→ℂ) := by
  let R := reverseReflect (k:=1) axis u
  have hK : IsCompact (R '' tsupport f) :=
    (show IsCompact (tsupport f) from hf).image (reverseReflect_continuous 1 axis u)
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  intro x hx
  have he : (reflectedTest axis u f : Configuration 1→ℂ) = star ∘ (f ∘ R) := by
    funext y
    exact reflectedTest_apply axis u f y
  rw [he,tsupport_comp_eq (by simp)] at hx
  have hp : R x∈tsupport f := tsupport_comp_subset_preimage f (reverseReflect_continuous 1 axis u) hx
  exact ⟨R x,hp,reverseReflect_involutive axis u x⟩

theorem compact_reflected_iff (axis : Fin 4) (u : ℝ) (f : JointTest 1) :
    HasCompactSupport (reflectedTest axis u f : Configuration 1→ℂ) ↔ HasCompactSupport (f : Configuration 1→ℂ) := by
  constructor
  · intro h
    simpa only [reflectedTest_involutive] using compact_reflected_forward axis u (reflectedTest axis u f) h
  · exact compact_reflected_forward _ _ _

theorem compact_smul_forward (c : ℂ) (f : JointTest 1)
    (hf : HasCompactSupport (f : Configuration 1→ℂ)) :
    HasCompactSupport ((c•f : JointTest 1) : Configuration 1→ℂ) := by
  apply (show IsCompact (tsupport f) from hf).of_isClosed_subset (isClosed_tsupport _)
  have he : (⇑(c•f : JointTest 1) : Configuration 1→ℂ) = fun y => c•f y := by ext; simp
  rw [he]
  exact tsupport_smul_subset_right (fun _ => c) f

theorem compact_smul_iff (c : ℂ) (hc : c≠0) (f : JointTest 1) :
    HasCompactSupport ((c•f : JointTest 1) : Configuration 1→ℂ) ↔ HasCompactSupport (f : Configuration 1→ℂ) := by
  constructor
  · intro h
    have he := compact_smul_forward c⁻¹ (c•f) h
    simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using he
  · exact compact_smul_forward _ _

/-- No physical reflection row is zero: follows from the previously audited
anti-linear matrix involution, using its literal monomial row. -/
theorem reflectPhase_ne_zero (axis : Fin 4) (a : Paper.Field) : reflectPhase axis a≠0 := by
  intro h
  have hz (l : Paper.Field) : targetReflectionCoeff axis a l=0 := by
    rw [targetReflectionCoeff_row,h]
    split <;> rfl
  have he := field_reflection_sum_involutive axis a a
  simp only [hz,star_zero,zero_mul,Finset.sum_const_zero] at he
  exact zero_ne_one he

theorem compact_reflectLetter (axis : Fin 4) (u : ℝ) (a : Letter) :
    HasCompactSupport ((reflectLetter axis u a).test : Configuration 1→ℂ) ↔
      HasCompactSupport (a.test : Configuration 1→ℂ) := by
  change HasCompactSupport ((reflectPhase axis a.label • reflectedTest axis u a.test : JointTest 1) : Configuration 1→ℂ) ↔ _
  rw [compact_smul_iff _ (reflectPhase_ne_zero _ _),compact_reflected_iff]

theorem compactWord_reflect (axis : Fin 4) (u : ℝ) (w : List Letter) :
    compactWord (reflectList (reflectLetter axis u) w) ↔ compactWord w := by
  unfold compactWord reflectList
  constructor
  · intro h a ha
    have he := h (reflectLetter axis u a) (List.mem_map.mpr ⟨a,List.mem_reverse.mpr ha,rfl⟩)
    exact (compact_reflectLetter axis u a).mp he
  · intro h a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (compact_reflectLetter axis u b).mpr (h b (List.mem_reverse.mp hb))

/-- Finite physical diagonal law on compact words suffices for the formal
zero restriction, which vanishes on all noncompact words. -/
theorem compactRestrict_diagonal (D : Coeff Letter)
    (h : ∀ p q,compactWord (p++q) → p≠[] → q≠[] → DisjointProfiles p q→D (p++q)=0) :
    DiagonalExponent (compactRestrict D) := by
  intro p q hp hq hd
  by_cases hw : compactWord (p++q)
  · rw [compactRestrict_at _ _ hw]
    exact h p q hw hp hq hd
  · exact compactRestrict_zero _ _ hw

theorem compactRestrict_reflect (axis : Fin 4) (u : ℝ) (D : Coeff Letter)
    (h : ∀ w,compactWord w → D (reflectList (reflectLetter axis u) w)=star (D w)) :
    Reflects (reflectLetter axis u) (compactRestrict D) := by
  intro w
  by_cases hw : compactWord w
  · rw [compactRestrict_at _ _ hw,compactRestrict_at _ _ ((compactWord_reflect axis u w).mpr hw)]
    exact h w hw
  · rw [compactRestrict_zero _ _ hw,compactRestrict_zero _ _ (fun h => hw ((compactWord_reflect axis u w).mp h)),star_zero]

theorem correctedValue_restrict_right (E F : Coeff Letter) (w : List Letter) (hw : compactWord w) :
    correctedValue grade E (compactRestrict F) w=correctedValue grade E F w := by
  unfold correctedValue
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [compactRestrict_at _ _ ((compactWord_split _ _ hp).mpr hw).2]

abbrev CompactHalf (axis : Fin 4) (u : ℝ) := {w : Half axis u // compactWord w.val}

/-- The actual reflected Gram congruence only needs the scalar correction's
equality at the reflected concatenation being evaluated. That word is compact
when both physical product halfwords are. No assumption about S' on the
artificial extension therefore enters this proof. -/
theorem compactProductHid (S S' : Hierarchy) (axis : Fin 4) (u : ℝ)
    (E : Coeff Letter) (w v : CompactHalf axis u)
    (hconv : ∀ z,compactWord z → wordEval S' z=correctedValue grade E (wordEval S) z)
    (evenE : EvenCoeff grade E) (reflectE : Reflects (reflectLetter axis u) E)
    (factorE : ∀ p q : List Letter,
      p.Sublist (reflectList (reflectLetter axis u) w.val.val) → q.Sublist v.val.val →
        E (p++q)=E p*E q) :
    halfGram S' actualJointTensor targetLabelReflection axis u (toHalf w.val) (toHalf v.val) =
      pairForm (halfGram S actualJointTensor targetLabelReflection axis u)
        (canonicalCorrection E w.val) (canonicalCorrection E v.val) := by
  let wc := w.val
  let vc := v.val
  have hwv : compactWord (reflectList (reflectLetter axis u) wc.val++vc.val) :=
    (compactWord_append _ _).mpr ⟨(compactWord_reflect axis u wc.val).mpr w.property,v.property⟩
  change sourceGram S' actualJointTensor targetLabelReflection axis u (toWord wc.val) (toWord vc.val) = _
  rw [productReflectionBinding S' axis u,hconv _ hwv,corrected_reflected_pair grade _
    (reflectLetter_grade axis u) E (wordEval S) _ _ evenE reflectE factorE]
  let K := sourceGram S actualJointTensor targetLabelReflection axis u
  have he : pairForm (halfGram S actualJointTensor targetLabelReflection axis u)
        (canonicalCorrection E wc) (canonicalCorrection E vc) =
      pairForm K (Finsupp.mapDomain toWord (correction grade E wc.val))
        (Finsupp.mapDomain toWord (correction grade E vc.val)) := by
    rw [← forgetCorrection E wc,← forgetCorrection E vc,pairForm_domain]
    rfl
  rw [he,pairForm_domain]
  unfold Step18Prep.correctedKernel pairForm
  apply Finsupp.sum_congr
  intro x hx
  apply Finsupp.sum_congr
  intro y hy
  change star ((correction grade E wc.val) x) * wordKernel (reflectLetter axis u) (wordEval S) x y * _ =
    star ((correction grade E wc.val) x) * K (toWord x) (toWord y) * _
  rw [show K (toWord x) (toWord y) = wordKernel (reflectLetter axis u) (wordEval S) x y from
    productReflectionBinding S axis u x y]

/-- End-to-end compact-only product PSD receiver from the actual local jets and
compact coefficient limits. The original full Gram PSD and finite physical
scalar diagonal/reflection laws on compact words are still source inputs;
the corrected hierarchy must match the computed compact product coefficients.
No independent C/PC limit or compact correction modulus remains. -/
theorem compactConnectedProductPSD (S S' : Hierarchy) (axis : Fin 4) (u a0 : ℝ)
    (ha0 : 0<a0) (s : CompactAveragedZTwoStage a0 (wordEval S))
    (hS' : ∀ w,compactWord w → wordEval S' w=connectedCorrected a0 (wordEval S) w)
    (hpos : NNKernel (halfGram S actualJointTensor targetLabelReflection axis u))
    (hdiag : ∀ p n v w,compactWord (v++w) → v≠[] → w≠[] → DisjointProfiles v w →
      (s.finite p n).delta (v++w)=0)
    (hreflect : ∀ p n w,compactWord w →
      (s.finite p n).delta (reflectList (reflectLetter axis u) w)=star ((s.finite p n).delta w)) :
    NNKernel (fun w v : CompactHalf axis u =>
      halfGram S' actualJointTensor targetLabelReflection axis u (toHalf w.val) (toHalf v.val)) := by
  let D := connectedCellDelta a0 (compactRestrict (wordEval S))
  let E := actualExp grade D
  let lim := s.restricted.scalarLimits ha0
  have h0 : D []=0 := lim.limitD_zero
  have hEven : EvenCoeff grade D := lim.limitD_even
  have hDdiag : DiagonalExponent D := s.restricted.delta_diagonal ha0 (fun p n => by
    rw [s.restricted_finite_delta]
    exact compactRestrict_diagonal _ (hdiag p n))
  have hDrefl : Reflects (reflectLetter axis u) D :=
    lim.limitD_reflect (reflectLetter axis u) (fun p n => by
      change Reflects (reflectLetter axis u) (s.restricted.finite p n).delta
      rw [s.restricted_finite_delta]
      exact compactRestrict_reflect _ _ _ (hreflect p n))
  have hEeven := actualExp_even grade D h0 hEven
  have hErefl := actualExp_reflects grade _ (reflectLetter_grade axis u) D hEven hDrefl
  have hconv (w : List Letter) (hw : compactWord w) :
      wordEval S' w=correctedValue grade E (wordEval S) w := by
    rw [hS' w hw]
    have he := congrFun (restrict_connectedCorrected a0 (wordEval S)) w
    rw [compactRestrict_at _ _ hw] at he
    change correctedValue grade E (compactRestrict (wordEval S)) w =
      connectedCorrected a0 (wordEval S) w at he
    rw [← he,correctedValue_restrict_right _ _ _ hw]
  intro m w
  obtain ⟨G⟩ := YM.Kernel.host hpos
  have h := Matrix.posSemidef_gram ℂ (fun i : Fin m => G.stems (canonicalCorrection E (w i).val))
  have he : Matrix.gram ℂ (fun i : Fin m => G.stems (canonicalCorrection E (w i).val)) =
      Matrix.of (fun i j => halfGram S' actualJointTensor targetLabelReflection axis u (toHalf (w i).val) (toHalf (w j).val)) := by
    ext i j
    rw [Matrix.gram_apply,Step19Prep.Completion.stems_inner G]
    exact (compactProductHid S S' axis u E (w i) (w j) hconv hEeven hErefl
      (actualFactorE D E hDdiag (actualExp_anchor grade D h0 hEven) (w i).val (w j).val)).symm
  rw [he] at h
  exact h

#print axioms compact_reflectLetter
#print axioms compactWord_reflect
#print axioms compactRestrict_diagonal
#print axioms compactRestrict_reflect
#print axioms correctedValue_restrict_right
#print axioms compactProductHid
#print axioms compactConnectedProductPSD
end Step17Prep.Jet
