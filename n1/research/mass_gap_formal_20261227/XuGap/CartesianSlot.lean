import XuGap.WilsonAction

/-!
# Cartesian slot expansions for the two displaced labels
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

variable {C} {u z : WeylPair} {s l v w a b : V} {t : ℝ}
    {I : Type} {P₀ : Separated I V} {L : I → ℝ → SpherePair V}
attribute [local instance] sphere_compact
variable {α : Type} {G : SphereFlows α} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A : AngleModes ρ G E)
variable [Fintype α]
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} (Y : SpecialTensor R) (src : ScalarSource C s l)
    (p₀ : ProbeWard P P₀ L) (hu : spinRay u 0 = 1)
variable (O : WilsonTable E V)
variable {A O Y} (d : OrderedOPE Y A O P₀ L s)
variable (tr : AngularTranslation ρ G F L)
variable {W : PointRotation (F.rightHook.q (spinUnit 1))}
    {K : OrbitalLift A B} {D : LeftCasimir P W} {r : RestAxes B u}
    {j : Fin O.n} {g : Λ} {b₀ c₀ : ℂ} {ξ : Momentum → V}
variable (H₀ : WilsonAction P W K O) (hs : ∀ g, R.act g s = s)
    (hl : ∀ g, R.act g l = l)

def AxisExpansion (ξ : Momentum → V) :=
  ∀ w : Momentum, ξ w = ∑ j, (w j:ℂ) • ξ (euclidAxis j)

theorem cartRead_axis (v : SpinSlot → V) : AxisExpansion (cartRead v) := by
  have h (j : Fin 4) : cartRead v (euclidAxis j) = pauliRead j v := by
    simp [cartRead,euclidAxis_read,ite_smul]
  intro w
  simp_rw [h]
  rfl

omit [MeasurableSpace Λ] in
theorem PointMultiplet.covector_axis (F : PointMultiplet Z.fields.susy V τ) (z : WeylPair) :
    AxisExpansion (F.covector z) := by
  have e : F.covector z = cartRead (fun x => F.slotA z x.1 (spinUnit x.2)) :=
    funext (fun w => F.one_slot w z)
  rw [e]
  exact cartRead_axis _

theorem SpecialTensor.velocity_axis (Y : SpecialTensor R) (u : WeylPair) :
    AxisExpansion (Y.velocity u) := cartRead_axis
      (fun x => F.columnB u (oppositeColumn u) (Y.site u) x.1 x.2)

#print axioms XuGap.cartRead_axis
#print axioms XuGap.PointMultiplet.covector_axis
#print axioms XuGap.SpecialTensor.velocity_axis

end XuGap
