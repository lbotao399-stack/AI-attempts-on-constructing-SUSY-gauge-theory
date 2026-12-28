import XuGap.LocalRadial

/-!
# Translation and charge actions through the physical momentum measurement
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : JointSpectrum H} {Ω : H} {E s t : ℝ}

theorem ShellTranslations.filterAt_commute {P : ℝ → H →L[ℂ] H}
    (T : ShellTranslations P Ω) (f : 𝓢(Momentum,ℂ)) (E s : ℝ)
    (L : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
    (h : ∀ B x, T.shift E x (L B) = L (T.shift E x B)) (B : H →L[ℂ] H) :
    T.filterAt f E s (L B) = L (T.filterAt f E s B) := by
  simp only [filterAt_apply,shellRead,h]
  rw [← L.integral_comp_comm ((T.regular E B).integrable (inverseKernel f) (s*E))]
  simp only [map_smul]

def bandTranslate (Q : H →L[ℂ] H) :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  (translationAction Q).mkContinuous (2*‖Q‖) fun B => by
    rw [translationAction,LinearMap.smul_apply,gradedAction_even,norm_smul,
      Complex.norm_I,one_mul]
    exact (norm_sub_le _ _).trans (by linarith [norm_mul_le Q B,norm_mul_le B Q])

variable (S : JointSpectrum H) (u : WeylPair) (he : 0 < E)
    (hΩ : S.cut 0 Ω = Ω) (f : 𝓢(Momentum,ℂ)) (s : ℝ)

omit [CompleteSpace H] in
include he in
theorem JointSpectrum.full_translation (B : H →L[ℂ] H) (x : Momentum) :
    S.fullShift E x (bandTranslate (rayMomentum S E u) B) =
      bandTranslate (rayMomentum S E u) (S.fullShift E x B) := by
  have k := (rayMultiplier_symbol E u).1
  have a : Commute (S.cut E) (rayMomentum S E u) := by
    rw [← S.ray_read]
    exact (S.cut_comm k E).symm
  have b (y) : Commute (rayMomentum S E u) (S.move y) := by
    rw [← S.ray_read]
    exact S.borel_commute k (translationWave_bounded _)
  change S.fullShift E x (translationAction _ B) = translationAction _ (S.fullShift E x B)
  rw [S.fullShift_apply he.le,S.fullShift_apply he.le,← S.transport_translation b]
  apply congrArg (S.transport x)
  simp only [compressed,translationAction,LinearMap.smul_apply,gradedAction_even,
    mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul]
  simp only [mul_assoc,a.eq]
  rw [← mul_assoc (rayMomentum S E u) (S.cut E),← a.eq,mul_assoc]

include he in
theorem JointSpectrum.filter_translation (B : H →L[ℂ] H) :
    (S.shellMotion hΩ).filterAt f E s (bandTranslate (rayMomentum S E u) B) =
      bandTranslate (rayMomentum S E u) ((S.shellMotion hΩ).filterAt f E s B) :=
  (S.shellMotion hΩ).filterAt_commute f E s _ (S.full_translation u he) B

include he in
theorem JointSpectrum.filter_charge {Q : H →L[ℂ] H} (a : Commute (S.cut E) Q)
    (b : ∀ x, Commute (S.move x) Q) (B : H →L[ℂ] H) :
    (S.shellMotion hΩ).filterAt f E s (bandAct Q false B) =
      bandAct Q false ((S.shellMotion hΩ).filterAt f E s B) :=
  (S.shellMotion hΩ).filterAt_commute f E s _ (fun D x => (S.full_even he a b D x).symm) B

omit [CompleteSpace H] in
include he in
theorem JointSpectrum.filter_shift (y : Momentum) (B : H →L[ℂ] H) :
    (S.shellMotion hΩ).filterAt f E s (S.fullShift E y B) =
      shellRead f (s*E) (fun x => S.fullShift E (x+y) B) := by
  rw [ShellTranslations.filterAt_apply]
  exact congrArg (shellRead f (s*E)) (funext fun x => S.fullShift_motion he.le x y B)

#print axioms XuGap.ShellTranslations.filterAt_commute
#print axioms XuGap.JointSpectrum.full_translation
#print axioms XuGap.JointSpectrum.filter_translation
#print axioms XuGap.JointSpectrum.filter_charge
#print axioms XuGap.JointSpectrum.filter_shift

end XuGap
