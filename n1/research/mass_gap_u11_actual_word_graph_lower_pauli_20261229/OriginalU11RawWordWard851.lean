import XuGap.OriginalU11RawFluxPhysical851

/-! The actual word matrix Ward identity determines the same field
action on the entire graph core; no separate postulated operator
identity is needed after literal raw word amplitudes are supplied. -/
noncomputable section
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
variable {H V:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [AddCommGroup V] [Module ℂ V] (S:JointSpectrum H)

theorem originalGraphDense_matrixEq851 (L:V→ₗ[ℂ] S.resolution.smooth)
    (hL:OriginalWordGraphDense851 S (LinearMap.range L))
    (A B:Module.End ℂ S.resolution.smooth)
    (hA:ActualSeminormRegular S A) (hB:ActualSeminormRegular S B)
    (h:∀ u v:V,⟪(A (L u):H),(L v:H)⟫_ℂ=⟪(B (L u):H),(L v:H)⟫_ℂ):A=B:=by
  have ha:=originalGraphDense_adjoint851 S hL (originalRegularSub851 S hA hB)
    (originalRegularZero851 S) (by
      intro u v
      obtain ⟨u₀,hu⟩:=u.property
      obtain ⟨v₀,hv⟩:=v.property
      rw [←hu,←hv]
      simp [LinearMap.sub_apply,Submodule.coe_sub,inner_sub_left,h u₀ v₀])
  ext x
  have hx:=ha x ((A-B) x)
  simp only [LinearMap.zero_apply,Submodule.coe_zero,inner_zero_right] at hx
  exact sub_eq_zero.mp (by
    have hh := inner_self_eq_zero.mp hx
    simpa [LinearMap.sub_apply,Submodule.coe_sub] using hh)

theorem originalGradedRegular851 (A B:Module.End ℂ S.resolution.smooth)
    (hA:ActualSeminormRegular S A) (hB:ActualSeminormRegular S B) (p:Bool):
    ActualSeminormRegular S (gradedDiff A B p):=by
  cases p
  · exact originalRegularSub851 S (ActualSeminormRegular.mul S hA hB)
      (ActualSeminormRegular.mul S hB hA)
  · exact ActualSeminormRegular.add S (ActualSeminormRegular.mul S hA hB)
      (ActualSeminormRegular.mul S hB hA)

variable [CompleteSpace H] (K:OriginalU11RawFlux851 (V:=V) S)
variable (F Y:Module.End ℂ S.resolution.smooth)
  (hF:ActualSeminormRegular S F) (hY:ActualSeminormRegular S Y)
  (i:Fin 2) (p:Bool)

include hF hY in
theorem originalRawWord_qWard851
  (h:∀ u v:V, (if p then
    ⟪(F (K.read u):H),(K.read (K.bar i v):H)⟫_ℂ+
      ⟪(F (K.read (K.q i u)):H),(K.read v:H)⟫_ℂ
    else ⟪(F (K.read u):H),(K.read (K.bar i v):H)⟫_ℂ-
      ⟪(F (K.read (K.q i u)):H),(K.read v:H)⟫_ℂ)
        =⟪(Y (K.read u):H),(K.read v:H)⟫_ℂ):
    gradedDiff (originalRawQ851 S K i) F p=Y:=by
  refine originalGraphDense_matrixEq851 S K.read K.graphDense _ _ ?_ hY ?_
  · exact originalGradedRegular851 S _ _
      ((K.wordFlux S).qReg i) hF p
  · intro u v
    have ha:=((K.wordFlux S).superalgebra S).adj i (F (K.read u)) (K.read v)
    change ⟪(originalRawQ851 S K i (F (K.read u)):H),(K.read v:H)⟫_ℂ=
      ⟪(F (K.read u):H),(originalRawBar851 S K i (K.read v):H)⟫_ℂ at ha
    rw [originalRawBar_read851] at ha
    cases p <;> simpa only [gradedDiff,if_true,if_false,Bool.false_eq_true,
      oddDiff,LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,
      Submodule.coe_add,Submodule.coe_sub,inner_add_left,inner_sub_left,
      originalRawQ_read851,ha] using h u v

include hF hY in
theorem originalRawWord_barWard851
  (h:∀ u v:V, (if p then
    ⟪(F (K.read u):H),(K.read (K.q i v):H)⟫_ℂ+
      ⟪(F (K.read (K.bar i u)):H),(K.read v:H)⟫_ℂ
    else ⟪(F (K.read u):H),(K.read (K.q i v):H)⟫_ℂ-
      ⟪(F (K.read (K.bar i u)):H),(K.read v:H)⟫_ℂ)
        =⟪(Y (K.read u):H),(K.read v:H)⟫_ℂ):
    gradedDiff (originalRawBar851 S K i) F p=Y:=by
  refine originalGraphDense_matrixEq851 S K.read K.graphDense _ _ ?_ hY ?_
  · exact originalGradedRegular851 S _ _
      ((K.wordFlux S).bReg i) hF p
  · intro u v
    have ha:=((K.wordFlux S).superalgebra S).adj_bar i (F (K.read u)) (K.read v)
    change ⟪(originalRawBar851 S K i (F (K.read u)):H),(K.read v:H)⟫_ℂ=
      ⟪(F (K.read u):H),(originalRawQ851 S K i (K.read v):H)⟫_ℂ at ha
    rw [originalRawQ_read851] at ha
    cases p <;> simpa only [gradedDiff,if_true,if_false,Bool.false_eq_true,
      oddDiff,LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,
      Submodule.coe_add,Submodule.coe_sub,inner_add_left,inner_sub_left,
      originalRawBar_read851,ha] using h u v

#print axioms XuGap.NativeSchwartz.originalGraphDense_matrixEq851
#print axioms XuGap.NativeSchwartz.originalGradedRegular851
#print axioms XuGap.NativeSchwartz.originalRawWord_qWard851
#print axioms XuGap.NativeSchwartz.originalRawWord_barWard851
end XuGap.NativeSchwartz
