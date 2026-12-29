import EnergyPair.SignedBounds

/-!
An equivalent presentation of the existing surface input using
one estimate per *signed* observable at the original Wilson value.
The angle, ray constraints, one-form arguments and primitive are
the same as in XuGap.SurfaceRemainders.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.EnergyPair

set_option maxHeartbeats 1000000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)
variable {α : Type} {G : SphereFlows α} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : AngleModes ρ G E) (O : WilsonTable E V)

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (Y : SpecialTensor R)


structure SignedSurface (Y : SpecialTensor R) (A : AngleModes ρ G E)
    (O : WilsonTable E V) (s : V) : Prop where
  local_c : O.integrable
  gradient : ∀ ω : UnitSphere₃, ω.val 0 = 0 → ∀ i : Fin 2,
    let v := F.oneForm (spaceVector (halfSite ω)) (spinUnit i)
    signedTail C (halfSite ω) (gradientRead C (halfSite ω) s v) (O.gradientAt A ω s v)
  current : ∀ ω : UnitSphere₃, ω.val 0 = 0 → ∀ u, spinRay u 0 = 1 → ⟪ω.val,spinRay u⟫_ℝ = 0 →
    signedTail C (halfSite ω) (currentRead C (halfSite ω) s (F.rayCurrent u))
      (O.rayValue A ω s (F.rayCurrent u))
  curl : ∀ ω : UnitSphere₃, ω.val 0 = 0 → ∀ u, spinRay u 0 = 1 → ⟪ω.val,spinRay u⟫_ℝ = 0 →
    let x := halfSite ω
    let a := F.rayCurrent u
    let v := F.oneForm (spaceVector x) (conj u)
    let b := Y.primitive u x
    signedTail C x (curlRead C x s a v b) (O.curlAt A ω s a v b)

theorem surface_iff (s : V) :
    SignedSurface Y A O s ↔ SurfaceRemainders Y A O s := by
  constructor
  · intro w
    refine ⟨w.local_c, ?_, ?_, ?_⟩
    · intro ω hw i
      exact (signed_tail_iff C (halfSite_ne hw) (read_gradient C _ _ _) _).mp
        (w.gradient ω hw i)
    · intro ω hw u hu hp
      exact (signed_tail_iff C (halfSite_ne hw) (read_current C _ _ _) _).mp
        (w.current ω hw u hu hp)
    · intro ω hw u hu hp
      exact (signed_tail_iff C (halfSite_ne hw) (read_curl C _ _ _ _ _) _).mp
        (w.curl ω hw u hu hp)
  · intro w
    refine ⟨w.local_c, ?_, ?_, ?_⟩
    · intro ω hw i
      exact (signed_tail_iff C (halfSite_ne hw) (read_gradient C _ _ _) _).mpr
        (w.gradient ω hw i)
    · intro ω hw u hu hp
      exact (signed_tail_iff C (halfSite_ne hw) (read_current C _ _ _) _).mpr
        (w.current ω hw u hu hp)
    · intro ω hw u hu hp
      exact (signed_tail_iff C (halfSite_ne hw) (read_curl C _ _ _ _ _) _).mpr
        (w.curl ω hw u hu hp)

theorem separate_sufficient (s : V) (w : SurfaceSource Y A O s) :
    SignedSurface Y A O s :=
  (surface_iff A O Y s).mpr (surface A O Y w)

#print axioms XuGap.EnergyPair.SignedSurface
#print axioms XuGap.EnergyPair.surface_iff
#print axioms XuGap.EnergyPair.separate_sufficient

end XuGap.EnergyPair
