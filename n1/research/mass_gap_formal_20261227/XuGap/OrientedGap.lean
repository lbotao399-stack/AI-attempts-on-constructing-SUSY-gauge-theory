import XuGap.OrientedSite
import XuGap.SegmentGap

/-!
# Gap from transverse segments and the one oriented special identity

The vector bound comes from the physical axial covariance by choosing
one transverse direction for every normalized ray. The segment used
in the energy estimate can then have any of the permitted directions.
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


variable {C} {s f : V} {j : ℝ} {u v : WeylPair}
  {T : SpinFrame Z u v} {m n : ℕ}

variable {l b : V} {z : WeylPair}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
  {w : Momentum} {K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H}

theorem OrientedSegments.axial (r : OrientedSegments C B s)
    (h : C.axialCovariance B) (p : ∀ i k, C.HasParity false (F.J i k)) :
    C.axialVector := by
  apply MultipletChart.axial_slots p
  apply h.orbit p
  intro u hu
  obtain ⟨w,hw,ht,k⟩ := spatial_normal u
  obtain ⟨m⟩ := r w hw ht
  obtain ⟨⟨o⟩,_⟩ := m.data u hu k
  exact ⟨o.turn.v,o.turn.frame,o.aligned⟩

theorem OrientedSegments.matches (r : OrientedSegments C B s) (a : ScalarSource C s l)
    (v : C.axialVector) : SegmentMatches C s := by
  intro w hw ht
  obtain ⟨m⟩ := r w hw ht
  refine ⟨m.x,m.nonzero,m.vector,m.K,?_⟩
  intro u hu k
  obtain ⟨⟨o⟩,g⟩ := m.data u hu k
  exact ⟨oppositeColumn u,o.primitive,oppositeColumn_unit hu,o.low_type v,
    o.motion a,⟨o.turn⟩,g⟩

variable [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    (C) (B) (hb : C.axialCovariance B)
    (A : CapLift Z.action) (k : C.realTests) {unit : V} (a : ScalarSource C s unit)
    (hv : C.mean s ≠ 0) (p : ∀ i j, C.HasParity false (F.J i j))

variable {U : SpinStress V} {κ : ℝ} {η₀ : ℂ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (h : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (hl : η₀ = Complex.I ∨ η₀ = -Complex.I)
    (i : TripleIndex → ι)
    (matchTest : ∀ p, C.represents (i p) (cartesian (F.tensor U κ η₀) p.1 p.2.1 p.2.2))

include hb A k a hv p h ht hk ha hl matchTest in
theorem MultipletChart.gap_of_oriented (r : OrientedSegments C B s)
    (loc : OperatorLocality Z.fields)
    (ward : WardLocality Z.fields) (hi : ∀ p, Z.fields.conjugate (i p) = i p)
    (stress : StressSystem Z.fields i) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by
  have g := r.axial hb p
  exact C.gap_of_segments B hb A k a hv g h ht hk ha hl i matchTest
    (r.matches a g) loc ward hi stress

#print axioms XuGap.OrientedSegments.axial
#print axioms XuGap.OrientedSegments.matches
#print axioms XuGap.MultipletChart.gap_of_oriented

end XuGap
