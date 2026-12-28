import XuGap.ChiralGap

/-!
# The spacelike restriction of the angular Wilson tensors

The coefficients of the constant part come from the scalar
insertion. Keep the nonconstant tensor at the actual direction.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable {R : PointLorentz C B} (r : RestAxes B u)
variable {P : PointParity R} {W : PointRotation (F.rightHook.q (spinUnit 1))}
  (h : R.Weights) {D : LeftCasimir P W}
variable (A : DottedContent D)
variable {I : Type} {P₀ : Separated I V} {Φ : AngularWord P₀ Unit} {L : FinitePart}
    {a₀ : MeanWard F u Φ}
variable (X : ChiralProduct P W s l Φ L)
variable {E₁ E₂ : Type}
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
  {Δ : AngularExpansion UnitSphere₃ E₁ E₂} {ω : UnitSphere₃}
variable (Y : SpecialTensor R) (T : CapLift Z.action) (a₁ : LeftCurrent W)

structure SpacelikeTrace (C : MultipletChart Z F) (x : Spatial)
    (s : V) (u : WeylPair) (K : ℝ → V) where
  order : ℕ
  err : ℝ → H →L[ℂ] H
  decay : ∃ C δ : ℝ, 0 < δ ∧ ∀ᶠ t in atTop, ‖err t‖ ≤ C * Real.exp (-δ * t)
  reads : ∀ᶠ t in atTop, ∀ c, 0 < c →
    C.lineW x s (F.rayCurrent u) (Real.exp (-t)) c = C.full (K t) c + J.restore order (err t) c

omit [MeasurableSpace Λ] in
theorem SpacelikeTrace.vanish {K : ℝ → V} (b : SpacelikeTrace C x s u K) :
    Tendsto b.err atTop (𝓝 0) := by
  obtain ⟨C,δ,hd,h⟩ := b.decay
  apply squeeze_zero_norm' h
  have w : Tendsto (fun t : ℝ => -δ*t) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hd)).mpr tendsto_id
  simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp w).const_mul C

variable {X} (N : AngularWord P₀ E₁)

omit [FiniteDimensional ℂ E₁] [FiniteDimensional ℂ E₂] in
theorem SpacelikeTrace.shared (k : X.mean.reads a₀)
    (b : SpacelikeTrace C x s u (fun t =>
      X.mean.coeff t (F.rayCurrent u) + N.localSum (Δ.ev ω) t)) :
    C.sharedRay a₀.U N (Δ.ev ω) x s u := by
  apply MultipletChart.shared_bound _ _ _ b.vanish (m := b.order)
  intro c hc
  filter_upwards [b.reads,k] with t ht he
  rw [ht _ hc,← he]
  rfl

#print axioms XuGap.SpacelikeTrace.vanish
#print axioms XuGap.SpacelikeTrace.shared

end XuGap
