import D4Bridge.PhysicalProfiles
import D4Bridge.RefinedRadial
import D4Bridge.RefinedPrimitive

/-! Use the original physical circles, preserving their single initial
identity and both chiralities. The remaining patch estimate is stated
only for odd slices of weight five halves. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} {v : ℂ} {y : Momentum}

theorem refined_profile (r : fineOdd Z) (d : PhysicalCircle C v y) :
    profileCircle C v y := by
  refine ⟨d.x,d.nonzero,d.vector,d.s,d.f,d.scalar,d.centered,d.K,fun u hu h => ?_⟩
  obtain ⟨z,b,hz,M,⟨L⟩,⟨a⟩⟩ := d.data u hu h
  refine ⟨z,b,hz,M,⟨L⟩,a,fun χ k => ?_⟩
  obtain ⟨R,p⟩ := χ.patch _ k
  exact ⟨fine_primitive r p a.even,fine_radial r d.nonzero hu p L⟩

section
variable [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    (C : MultipletChart Z F)
    (B : SpinKinematics Z.action) (hb : C.axialCovariance B)

variable (hv : v ≠ 0)
    (A : CapLift Z.action) (k : C.realTests)
    (c : PhysicalCircles C v) (r : fineOdd Z)

variable {U : SpinStress V} {κ : ℝ} {l : ℂ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (h : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (hl : l = Complex.I ∨ l = -Complex.I)
    (i : TripleIndex → ι)
    (matchTest : ∀ p, C.represents (i p) (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2))
    (w : WardLocality Z.fields)

include hb hv A k c r h ht hk ha hl matchTest w in
theorem gap_of_refined_odd (hi : ∀ p, Z.fields.conjugate (i p) = i p)
    (stress : StressSystem Z.fields i) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by
  exact gap_of_physical_profiles C B hb hv A k
    (fun a ha ht => refined_profile r (Classical.choice (c a ha ht)))
    h ht hk ha hl i matchTest w hi stress

end

#print axioms XuGap.NativeSchwartz.refined_profile
#print axioms XuGap.NativeSchwartz.gap_of_refined_odd
end XuGap.NativeSchwartz
