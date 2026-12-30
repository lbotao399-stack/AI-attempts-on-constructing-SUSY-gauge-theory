import XuGap.OrientedBoost
import XuGap.OrientedMatch
import XuGap.RadialDirections
import XuGap.SphereGradient

/-!
# One angular decomposition in each transverse direction

No local primitive, boost decomposition of its output, integrated
gradient or rotated expansion is an independent matching input.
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

structure AngularRay (X : ChiralProduct P W s l Φ L) (h : R.Weights)
    (Δ : AngularExpansion UnitSphere₃ E₁ E₂) (ω : UnitSphere₃)
    (G : GradientOPE C s x P₀ E₂) (r : RestAxes B u) where
  mean : MeanWard F u Φ
  coeff : X.mean.reads mean
  angular : AngularMotion Δ G.N (conj u) (F.nullD u) (F.rightHook.q (oppositeColumn u))
  stabilizer : AngularStabilizer angular (r.pointBoost P h) ω
  shared : C.sharedRay mean.U angular.U (Δ.ev ω) x s u

variable {X r h Y} {G : GradientOPE C s x P₀ E₂}

variable (d₀ : RadialInputs Y s) (k : AngularRay X h Δ ω G r)
    (hn : ‖x‖ = 1/2) (hx : ⟪spaceVector x,spinRay u⟫_ℝ = 0)

include T a₁ d₀ k hn hx in
theorem AngularRay.matched :
    Nonempty (PhysicalMatch C x s u (oppositeColumn u) (G.gradient h A X Δ ω)) := by
  have hx₀ : x ≠ 0 := by
    rintro rfl
    norm_num at hn
  let o := Y.oriented T X.src P.axial r hx
  obtain ⟨j⟩ := d₀ _ hn _ r.lab hx
  obtain ⟨j'⟩ := d₀.aligned r hx hn
  exact (X.frame r h A a₁ k.coeff).matched (K := G.data h A X Δ ω) X.src k.angular o rfl
    hx₀ k.stabilizer k.shared (G.along _) (r.pointAxes P h) j.along j'.along (A.terms r h X.Y)

end XuGap
