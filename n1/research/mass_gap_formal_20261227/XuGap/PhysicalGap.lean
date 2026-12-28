import XuGap.BothCircles
import XuGap.RootGap

/-!
# One oriented physical collision suffices for the gap

The reflected estimate is proved by adjunction. Both orientations,
the vacuum spectral calculus and the final operator norm estimate
refer to the given continuum sector. The last implication records
explicit sufficient matching inputs, including the shared limit.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    (C : MultipletChart Z F)
    (B : SpinKinematics Z.action) (hb : C.axialCovariance B)
    (T : CapLift Z.action) (k : C.realTests) {v : ℂ} (hv : v ≠ 0)

variable {U : SpinStress V} {κ : ℝ} {l : ℂ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (h : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (hl : l = Complex.I ∨ l = -Complex.I)
    (i : TripleIndex → ι)
    (matchTest : ∀ p, C.represents (i p) (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2))

include hb T k hv h ht hk ha hl matchTest in
theorem MultipletChart.gap_of_physical_circles (a : PhysicalCircles C v)
    (loc : OperatorLocality Z.fields)
    (ward : WardLocality Z.fields) (hi : ∀ p, Z.fields.conjugate (i p) = i p)
    (stress : StressSystem Z.fields i) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by
  obtain ⟨d,d'⟩ := a.both T k (S := 1)
  exact C.gap_of_roots B hb hv d d' h ht hk ha hl i matchTest loc ward hi stress

variable {Ω A W I : Type} [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {D : AngularExpansion Ω A W} {P : Separated I V} {S : DottedSpin V WeylPair}
  {L : FinitePart}

include hb T k hv h ht hk ha hl matchTest in
theorem MultipletChart.gap_of_collision_inputs
    (a : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      ∃ K : UnitGradient D S P (H →L[ℂ] H), Nonempty (CircleInputs C v w K L))
    (loc : OperatorLocality Z.fields)
    (ward : WardLocality Z.fields) (hi : ∀ p, Z.fields.conjugate (i p) = i p)
    (stress : StressSystem Z.fields i) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by
  refine C.gap_of_physical_circles B hb T k hv h ht hk ha hl i matchTest ?_ loc ward hi stress
  intro w hw ht'
  obtain ⟨_,⟨c⟩⟩ := a w hw ht'
  exact ⟨c.physical⟩

#print axioms XuGap.MultipletChart.gap_of_physical_circles
#print axioms XuGap.MultipletChart.gap_of_collision_inputs

end XuGap
