import XuGap.FiniteDensity
import XuGap.SpectrumGap

/-!
# The local spectral model for countably generated field labels

Only integer cuts on generators enter the countable family.
The conclusion and the measurement argument continue to use H.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}

def countableFields (V : Type) [AddCommGroup V] [Module ℂ V] : Prop :=
  ∃ A : Set V, A.Countable ∧ Submodule.span ℂ A = ⊤

theorem MultipletChart.local_spectrum (C : MultipletChart Z F) (hc : countableFields V) :
    ∃ μ, IsFiniteMeasure μ ∧
      Nonempty (SpectralCoordinates J μ SpectralFiber C.vacuumScope) := by
  obtain ⟨A,hA,h⟩ := hc
  letI := hA.to_subtype
  let a : ℕ × A → H := fun p => C.vacuumVector p.1 p.2
  obtain ⟨u,hu⟩ := countable_iff_exists_subset_range.mp (countable_range a)
  have hu' (n : ℕ) : Submodule.span ℂ A ≤ (J.finitePart u).comap (C.vacuumVector n) := by
    apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨i,hi⟩ := hu (mem_range_self (f := a) (n,⟨v,hv⟩))
    change a (n,⟨v,hv⟩) ∈ J.finitePart u
    rw [← hi]
    exact J.generator_mem u i
  apply J.local_coordinates u
  rintro _ ⟨e,he,v,rfl⟩
  have t : C.vacuumVector ⌈e⌉₊ v ∈ J.finitePart u :=
    hu' ⌈e⌉₊ (show v ∈ Submodule.span ℂ A by rw [h]; trivial)
  rw [← C.restrict_vacuum he (Nat.le_ceil e)]
  exact J.finitePart_read u t (energySymbol_bounded e)

variable [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    (C : MultipletChart Z F)
    (B : SpinKinematics Z.action) (hb : C.axialCovariance B)

variable {v : ℂ} {S : ℝ} {O W : Type} [Ring O] [Algebra ℂ O]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hv : v ≠ 0)
    (d : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      CircleData O W Z.shell S C.primary v w)
    (d' : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      CircleData O W Z.shell.reflect S C.secondary (conj v) w)

variable {U : SpinStress V} {κ : ℝ} {l : ℂ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (h : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (hl : l = Complex.I ∨ l = -Complex.I)
    (hs : 1 ≤ S)
    (i : TripleIndex → ι)
    (matchTest : ∀ p, C.represents (i p) (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2))


include hb hv d d' h ht hk ha hl hs matchTest in
theorem MultipletChart.countable_gap (hc : countableFields V) (loc : OperatorLocality Z.fields)
    (ward : WardLocality Z.fields) (hi : ∀ p, Z.fields.conjugate (i p) = i p)
    (stress : StressSystem Z.fields i) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by

  obtain ⟨μ,hμ,⟨a⟩⟩ := C.local_spectrum hc
  letI := hμ
  exact C.gap_of_circles a B hb hv d d' h ht hk ha hl hs i matchTest loc ward hi stress

#print axioms XuGap.MultipletChart.local_spectrum
#print axioms XuGap.MultipletChart.countable_gap

end XuGap
