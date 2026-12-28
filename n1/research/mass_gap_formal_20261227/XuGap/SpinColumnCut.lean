import XuGap.ScaledSpinBand

/-!
# Compatibility of the scaled inner variations with the orbit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


theorem ContinuumSector.cut_pair {b : ℝ} (i : Fin 2) :
    Commute (S.cut b) (X.fields.susy.bandQ X.energy i b) ∧
    Commute (S.cut b) (X.fields.susy.bandBar X.energy i b) := by
  by_cases h : 0 ≤ b
  · rw [Superalgebra.bandQ,Superalgebra.bandBar,dif_pos h,dif_pos h]
    have he (x : H) : X.energy.core h (S.cut b x) = X.energy.core h x :=
      Subtype.ext (X.energy.core_fixed h x)
    constructor
    · apply ContinuousLinearMap.ext
      intro x
      change S.cut b (X.fields.susy.Q i (X.energy.core h x)) =
        (X.fields.susy.Q i (X.energy.core h (S.cut b x)) : H)
      rw [he]
      exact (X.fields.susy.preserve X.energy h (X.energy.core_fixed h _) i).1
    apply ContinuousLinearMap.ext
    intro x
    change S.cut b (X.fields.susy.bar i (X.energy.core h x)) =
      (X.fields.susy.bar i (X.energy.core h (S.cut b x)) : H)
    rw [he]
    exact (X.fields.susy.preserve X.energy h (X.energy.core_fixed h _) i).2
  simp [Superalgebra.bandQ,Superalgebra.bandBar,h,Commute,SemiconjBy]

variable (e : GapScale) (u : WeylPair) {E : ℝ}

theorem ContinuumSector.column_exchange (E : ℝ) :
    Commute (S.cut (E*e)) (X.columnQ e u E) ∧ Commute (S.cut (E*e)) (X.columnBar e u E) :=
  ⟨commute_scale (spin_commutes u fun i => (X.cut_pair i).1) _,
    commute_scale (spin_commutes (conj u) fun i => (X.cut_pair i).2) _⟩

theorem ContinuumSector.column_motion (E : ℝ) (x : Momentum) :
    Commute (X.columnQ e u E) (S.move x) ∧ Commute (X.columnBar e u E) (S.move x) := by
  by_cases h : 0 ≤ E*e
  · have a := X.spin_motion u h x
    exact ⟨(commute_scale a.1.symm _).symm,(commute_scale a.2.symm _).symm⟩
  simp [columnQ,columnBar,spinBandQ,spinBandBar,spinEval,Superalgebra.bandQ,Superalgebra.bandBar,
    h,Commute,SemiconjBy]

omit [CompleteSpace H] in
theorem commute_variation {P Q : H →L[ℂ] H} (h : Commute P Q) (Y : H →L[ℂ] H) :
    compressed P (bandAct Q false Y) = bandAct Q false (compressed P Y) := by
  change P * (rotatedAction Q false Y) * P = rotatedAction Q false (P * Y * P)
  simp only [rotatedAction,LinearMap.smul_apply,gradedAction_even,mul_smul_comm,smul_mul_assoc,
    mul_sub,sub_mul]
  rw [← mul_assoc P Q,h.eq]
  simp only [mul_assoc,h.eq]

def variationSlice (Q D : ℝ → H →L[ℂ] H) (b : ℝ) := bandAct (Q b) false (D b)

omit [CompleteSpace H] in
theorem slice_variation {D Q : ℝ → H →L[ℂ] H}
    (hc : Commute (S.cut (E*e)) (Q E)) (hm : ∀ y, Commute (Q E) (S.move y)) (x : Momentum) :
    sliceTranslate S e (variationSlice Q D) E x =
      bandAct (Q E) false (sliceTranslate S e D E x) := by
  simp only [sliceTranslate,JointSpectrum.moving,variationSlice,commute_variation hc]
  change S.transport _ (rotatedAction _ false _) = rotatedAction _ false _
  simp only [rotatedAction,LinearMap.smul_apply,gradedAction_even,map_smul,map_sub,
    S.transport_left hm,S.transport_right hm]

#print axioms XuGap.ContinuumSector.cut_pair
#print axioms XuGap.ContinuumSector.column_exchange
#print axioms XuGap.ContinuumSector.column_motion
#print axioms XuGap.commute_variation
#print axioms XuGap.slice_variation

end XuGap
