import XuGap.BoostReframe

/-!
# Both Weyl coordinate systems carry the same physical derivative
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {Ω : H} {E s t : ℝ}
    {P : ℝ → H →L[ℂ] H} {j K : ℝ}
    {A : ℝ → Momentum → H →L[ℂ] H} {B : Momentum → H →L[ℂ] H}
    (J : Momentum ≃ₗᵢ[ℝ] Momentum) (ht : ∀ k, J k 0 = k 0)

variable {v d : Momentum}

theorem reframe_line {x : Momentum} {b : H →L[ℂ] H}
    (h : HasLineDerivAt ℝ B b (J x) d) (hd : J v = d) :
    HasLineDerivAt ℝ (fun y => B (J y)) b x v := by
  unfold HasLineDerivAt at h ⊢
  simpa only [map_add,map_smul,hd] using h

def EvenDirection.reframe (a : EvenDirection E j K d B)
    (ht : ∀ k, J k 0 = k 0) (hd : J v = d) :
    EvenDirection E j K v (fun x => B (J x)) where
  Q := a.Q
  bar := a.bar
  P := a.P
  mixed := a.mixed
  boundQ := a.boundQ
  boundBar := a.boundBar
  deriv x := reframe_line J (a.deriv (J x)) hd
  innerQ := a.innerQ.reframe J ht
  innerBar := a.innerBar.reframe J ht

def TimelikeEven.reframe (a : TimelikeEven P Ω j d A) (hd : J v = d) :
    TimelikeEven P Ω j v (fun e x => A e (J x)) where
  Q := a.Q
  bar := a.bar
  L := a.L
  mixed := a.mixed
  bound := a.bound
  zero := a.zero
  preserve := a.preserve
  deriv e he hu x := reframe_line J (a.deriv e he hu (J x)) hd
  innerQ := a.innerQ.reframe J
  innerBar := a.innerBar.reframe J

def EvenShellFamily.reframe (a : EvenShellFamily P Ω j K d A)
    (ht : ∀ k, J k 0 = k 0) (hd : J v = d) :
    EvenShellFamily P Ω j K v (fun e x => A e (J x)) where
  regular e h k := (a.regular e h k).reframe J
  frame e h k := (a.frame e h k).reframe J ht hd
  interior := a.interior.reframe J hd

variable (S : JointSpectrum H) (u : WeylPair) (he : 0 < E) (hd : J v = spinRay u)
    {T : ShellTranslations S.interiorCut Ω}
    (hT : ∀ e x, T.shift e x = S.fullShift e (J x))

include he hd hT in
theorem JointSpectrum.derivative_axes (D : H →L[ℂ] H) (x : Momentum) :
    HasLineDerivAt ℝ (fun y => T.shift E y D)
      (bandTranslate (rayMomentum S E u) (T.shift E x D)) x v := by
  simp only [hT]
  exact reframe_line J (B := fun y => S.fullShift E y D) (S.polar_derivative u he D (J x)) hd

include he hT in
theorem JointSpectrum.shift_axes (f : 𝓢(Momentum,ℂ)) (s : ℝ) (y : Momentum)
    (D : H →L[ℂ] H) :
    T.filterAt f E s (T.shift E y D) = shellRead f (s*E) (fun x => T.shift E (x+y) D) := by
  simp only [ShellTranslations.filterAt_apply,hT,map_add,S.fullShift_motion he.le]

variable [CompleteSpace H]
include he hT in
theorem JointSpectrum.translation_axes (f : 𝓢(Momentum,ℂ)) (s : ℝ) (D : H →L[ℂ] H) :
    T.filterAt f E s (bandTranslate (rayMomentum S E u) D) =
      bandTranslate (rayMomentum S E u) (T.filterAt f E s D) :=
  T.filterAt_commute f E s _ (fun B x => by rw [hT]; exact S.full_translation u he B _) D

include he hT in
theorem JointSpectrum.charge_axes {Q : H →L[ℂ] H}
    (a : Commute (S.cut E) Q) (b : ∀ x, Commute (S.move x) Q)
    (f : 𝓢(Momentum,ℂ)) (s : ℝ) (D : H →L[ℂ] H) :
    T.filterAt f E s (bandAct Q false D) = bandAct Q false (T.filterAt f E s D) :=
  T.filterAt_commute f E s _ (fun B x => by rw [hT]; exact (S.full_even he a b B _).symm) D

#print axioms XuGap.reframe_line
#print axioms XuGap.JointSpectrum.derivative_axes
#print axioms XuGap.JointSpectrum.shift_axes
#print axioms XuGap.JointSpectrum.translation_axes
#print axioms XuGap.JointSpectrum.charge_axes

end XuGap
