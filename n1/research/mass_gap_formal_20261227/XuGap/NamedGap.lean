import XuGap.FixedSector
import XuGap.RealNames
import XuGap.NormalizedStressGap
import XuGap.FieldNames
import XuGap.BoundedLocality

/-!
# Physical circle criterion with internal tensor names and local Ward actions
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
variable {R : PointLorentz C B} (P : PointParity R)

include hb T k hv h ht hk ha hl P in
theorem MultipletChart.gap_of_named_fields (a : PhysicalCircles C v)
    (loc : BoundedLocality Z.fields) (allNames : C.exhausts)
    (norm : StressNormalization C U) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by
  let i := C.hookNames U κ l
  have matchTest := C.names_hook U norm.even κ l
  have hi (p : TripleIndex) : Z.fixedNames.fields.conjugate (i p) = i p :=
    Z.fields.fixed_real (MultipletChart.real_hooks h ht hl k κ p)
  obtain ⟨d,d'⟩ := a.both T k (S := 1)
  have system : StressSystem Z.fields i := norm.realize P i matchTest hl
  exact C.fixedNames.gap_of_roots B hb hv d d' h ht hk ha hl i matchTest
    ((bounded_iff_operator Z.fields).mp loc) allNames.ward hi (StressSystem.fixedNames i system)

#print axioms XuGap.MultipletChart.gap_of_named_fields

end XuGap
