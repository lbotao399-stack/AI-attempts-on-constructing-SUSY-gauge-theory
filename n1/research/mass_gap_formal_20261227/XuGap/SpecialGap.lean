import XuGap.SpecialInputs
import XuGap.OrientedGap

/-!
# The gap with the actual scalar and the oriented special identity

Only one chirality enters the collision hypotheses.
Every direction uses the same scalar and vacuum.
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
    (T : CapLift Z.action) (k : C.realTests) {s unit : V} (a : ScalarSource C s unit)
    (hξ : (C.mean s)^2 ≠ 0) (p : ∀ i j, C.HasParity false (F.J i j))

variable {U : SpinStress V} {κ : ℝ} {l : ℂ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (h : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (hl : l = Complex.I ∨ l = -Complex.I)
    (i : TripleIndex → ι)
    (matchTest : ∀ p, C.represents (i p) (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2))

variable {Ω A W I : Type} [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {D : AngularExpansion Ω A W} {P : Separated I V} {S : DottedSpin V WeylPair}
  {L : FinitePart}

include hb T k a hξ p h ht hk ha hl matchTest in
theorem MultipletChart.gap_of_special
    (r : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      ∃ K : UnitGradient D S P (H →L[ℂ] H), Nonempty (SpecialInputs C B s w K L))
    (loc : OperatorLocality Z.fields)
    (ward : WardLocality Z.fields) (hi : ∀ p, Z.fields.conjugate (i p) = i p)
    (stress : StressSystem Z.fields i) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by
  have hv : C.mean s ≠ 0 := by
    intro q
    exact hξ (by simp [q])
  exact C.gap_of_oriented B hb T k a hv p h ht hk ha hl i matchTest
    (SpecialInputs.oriented a r) loc ward hi stress

#print axioms XuGap.MultipletChart.gap_of_special

end XuGap
