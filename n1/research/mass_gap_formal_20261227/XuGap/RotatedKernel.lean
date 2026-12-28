import XuGap.AxisField

/-!
# Rotating the entire two-sided weighted Wilson kernel

The member at Doppler factor one commutes with every truncated
power of 1 + H. Conjugation therefore preserves both the weight
exponent and the remainder bound.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {G : LorentzAction J Λ} (B : AdaptedBoost G 1) {c : ℝ}

omit [CompleteSpace H] in
theorem AdaptedBoost.axis_generator (c : ℝ) (x : H) :
    J.axisMoment 0 c ((G.motion B.g).W x) =
      (G.motion B.g).W (J.axisMoment 0 c x) := by
  have k : momentumSymbol 0 c ∘ G.momentum B.g = momentumSymbol 0 c := by
    funext p
    have a := G.mass B.g p
    rw [B.axis_energy] at a
    have l : ‖(G.momentum B.g p).2‖ = ‖p.2‖ := by
      nlinarith [norm_nonneg p.2,norm_nonneg (G.momentum B.g p).2]
    simp only [Function.comp_apply,momentumSymbol,component_zero,B.axis_energy,l]
  rw [JointSpectrum.axisMoment,(G.motion B.g).implement _ (momentum_bounded _ _),k]

omit [CompleteSpace H] in
theorem AdaptedBoost.axis_power (m : ℕ) (c : ℝ) (x : H) :
    J.powerCut m c ((G.motion B.g).W x) =
      (G.motion B.g).W (J.powerCut m c x) := by
  induction m with
  | zero => exact B.axis_cut _ _
  | succ m ih =>
    simp only [JointSpectrum.powerCut,ContinuousLinearMap.mul_apply,ih,
      ContinuousLinearMap.add_apply,B.axis_cut,B.axis_generator,map_add]

def AdaptedBoost.axisKernel : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ContinuousLinearMap.mulLeftRight ℂ _
    (G.motion B.g).W.toContinuousLinearEquiv.toContinuousLinearMap
    (G.motion B.g).W.symm.toContinuousLinearEquiv.toContinuousLinearMap

omit [CompleteSpace H] in
theorem AdaptedBoost.axis_apply (D : H →L[ℂ] H) (x : H) :
    B.axisKernel D ((G.motion B.g).W x) = (G.motion B.g).W (D x) := by
  change (G.motion B.g).W (D ((G.motion B.g).W.symm ((G.motion B.g).W x))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

omit [CompleteSpace H] in
theorem AdaptedBoost.axis_isometric (D : H →L[ℂ] H) :
    ‖B.axisKernel D‖ = ‖D‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    obtain ⟨x,rfl⟩ := (G.motion B.g).W.surjective y
    rw [B.axis_apply,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    exact D.le_opNorm x
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  simpa only [B.axis_apply,LinearIsometryEquiv.norm_map] using
    (B.axisKernel D).le_opNorm ((G.motion B.g).W x)

omit [CompleteSpace H] in
theorem AdaptedBoost.axis_restore (m : ℕ) (D : H →L[ℂ] H) (c : ℝ) :
    B.axisKernel (J.restore m D c) = J.restore m (B.axisKernel D) c := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (G.motion B.g).W.surjective y
  simp only [B.axis_apply,J.restore_eq,ContinuousLinearMap.mul_apply,B.axis_power]

#print axioms XuGap.AdaptedBoost.axis_generator
#print axioms XuGap.AdaptedBoost.axis_power
#print axioms XuGap.AdaptedBoost.axis_apply
#print axioms XuGap.AdaptedBoost.axis_isometric
#print axioms XuGap.AdaptedBoost.axis_restore

end XuGap
