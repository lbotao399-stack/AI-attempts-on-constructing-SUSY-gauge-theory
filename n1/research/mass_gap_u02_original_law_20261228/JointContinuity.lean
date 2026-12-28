import XuGap.ContactSource

/-!
# Joint source continuity on the original ensemble

The physical matrix is never extended in an observable. Its continuous
representative enters only the regularity proof at zero gauge weight.
-/

noncomputable section
open Matrix MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01

variable {k N : ℕ} {X I : Type*} [TopologicalSpace X]

theorem jointRows_continuous {B F : X → Matrix (Fin k) I ℂ} (hb : Continuous B)
    (hf : Continuous F) : Continuous (fun x => jointRows (B x) (F x)) := by
  apply continuous_matrix
  intro i j
  cases j with
  | inl a => exact (continuous_apply a).comp ((continuous_apply i).comp hb)
  | inr a => exact (continuous_apply a).comp ((continuous_apply i).comp hf)

theorem jointForm_continuous {A E : X → CBlock I} (ha : Continuous A) (he : Continuous E) :
    Continuous (fun x => jointForm (A x) (E x)) := by
  apply continuous_matrix
  intro i j
  rcases i with a | a <;> rcases j with b | b
  · exact (continuous_apply b).comp ((continuous_apply a).comp ha)
  · exact continuous_const
  · exact continuous_const
  exact (continuous_apply b).comp ((continuous_apply a).comp he)

theorem slotWord_continuous [Fintype I] [DecidableEq I] (o : I ≃ Fin N) (hn : 0 < N)
    {A : X → CBlock I} {B : X → Matrix (Fin k) I ℂ} (ha : Continuous A) (hb : Continuous B) :
    Continuous (fun x => slotWord o (A x) (B x)) := by
  by_cases h : k ≤ N ∧ (N-k)%2 = 0
  · have hr : k + ((N-k)/2)*2 = N := by omega
    simp_rw [slotWord_top o hn _ _ hr]
    exact sourceTop_continuous _ ha hb
  simp only [slotWord_missing o hn _ _ h]
  exact continuous_const

variable {r : ActualU1FiniteRegulator} {B F : r.gaugeConfig → Matrix (Fin k) r.slots ℂ}

theorem originalForm_represented (r : ActualU1FiniteRegulator) : onOriginal r (actualU1Form r) :=
  ⟨_,majoranaExtension_continuous masslessTuning,fun U h =>
    (majoranaExtension_eq_actual r.beta _ U
      (ActualU1AdmittedPolarityU01.actual_slack_admitted r.beta U h)).symm⟩

theorem originalJoint_continuous (hb : onOriginal r B) (hf : onOriginal r F) :
    Continuous (fun U => originalJoint r U (B U) (F U)) := by
  obtain ⟨A,hA,eA⟩ := originalForm_represented r
  obtain ⟨D,hD,eD⟩ := hb
  obtain ⟨G,hG,eG⟩ := hf
  have hn := slotCount_pos r.geometry.n
  have he : (fun U => originalJoint r U (B U) (F U)) =
      fun U => (ActualFiniteSU2OverlapU01.gaugeDensity r.beta U : ℂ) *
        jointWord (slotOrder r.geometry.n) (A U) (-charge) (D U) (G U) := by
    funext U
    by_cases h : originalActive r U
    · rw [originalJoint,eA U h,eD U h,eG U h]
    unfold originalActive at h
    simp [originalJoint,not_ne_iff.mp h]
  rw [he]
  exact (Complex.continuous_ofReal.comp (tuple_density_continuous r.beta)).mul
    (slotWord_continuous (jointOrder (slotOrder r.geometry.n)) (by omega)
      (jointForm_continuous hA continuous_const) (jointRows_continuous hD hG))

theorem originalCorrected_integrable (hb : onOriginal r B) :
    Integrable (fun U => originalCorrected r U (B U)) (linkMeasure r.geometry.n) := by
  haveI : IsFiniteMeasure (linkMeasure r.geometry.n) := by unfold linkMeasure; infer_instance
  exact (originalJoint_continuous hb hb).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end XuGap

#print axioms XuGap.jointRows_continuous
#print axioms XuGap.jointForm_continuous
#print axioms XuGap.slotWord_continuous
#print axioms XuGap.originalForm_represented
#print axioms XuGap.originalJoint_continuous
#print axioms XuGap.originalCorrected_integrable
