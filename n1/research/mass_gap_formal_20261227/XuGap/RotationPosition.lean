import XuGap.BoostEnergy

/-!
# Recovering the action on positions from duality of the waves
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E : ℝ}

theorem frequency_injective : Function.Injective timePhase := by
  intro a b h
  have hd (z : ℝ) : HasDerivAt (timePhase z) ((z : ℂ)*Complex.I) 0 := by
    have ha := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      (z : ℂ)).mul_const Complex.I).cexp
    unfold timePhase
    simpa using ha
  have ha := hd a
  rw [h] at ha
  exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (ha.unique (hd b)))

theorem wave_injective {p q : FourMomentum}
    (h : ∀ z, translationWave p z = translationWave q z) : p = q := by
  have hc (i : Fin 4) : component i p = component i q := by
    apply frequency_injective
    funext t
    have he (x y : FourMomentum) : translationWave x y = translationWave y x := by
      rw [translationWave,translationWave,real_inner_comm,mul_comm x.1]
    rw [← axis_wave,← axis_wave,he _ p,he _ q,h]
  apply Prod.ext
  · simpa only [component_zero] using hc 0
  · ext i
    simpa only [component_succ] using hc i.succ

theorem LorentzAction.turn_position (A : LorentzAction S L) (a : L)
    {R : Spatial ≃ₗᵢ[ℝ] Spatial} (hr : A.momentum a = spatialTurn R) (x : Momentum) :
    splitPosition (A.position a x) = spatialTurn R (splitPosition x) := by
  have h : spatialTurn R.symm (splitPosition (A.position a x)) = splitPosition x := by
    apply wave_injective
    intro p
    rw [← spatialTurn_wave,← hr,A.dual]
  rw [← h]
  simp [spatialTurn]

def LorentzAction.turn_isometry (A : LorentzAction S L) (a : L)
    {R : Spatial ≃ₗᵢ[ℝ] Spatial} (hr : A.momentum a = spatialTurn R) :
    Momentum ≃ₗᵢ[ℝ] Momentum where
  toLinearEquiv := A.position a
  norm_map' x := by
    have ht : A.position a x 0 = x 0 := congrArg Prod.fst (A.turn_position a hr x)
    have hs : ‖A.position a x‖^2 = ‖x‖^2 := by
      rw [split_square,split_square,ht,A.turn_position a hr]
      simp [spatialTurn]
    nlinarith [norm_nonneg x,norm_nonneg (A.position a x)]

#print axioms XuGap.frequency_injective
#print axioms XuGap.wave_injective
#print axioms XuGap.LorentzAction.turn_position

end XuGap
