import D4Bridge.ObservedSpin

/-! A common finite list of spin monomials for one field is enough. Its scalar coefficients can depend arbitrarily on both vectors. No continuity or algebraic structure is imposed on them. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V}
    (par : testParity C) (det : slotDetection C) (cover : pointLabels C)
def pointTests (C : MultipletChart Z F) :
    V →ₗ[ℂ] (J.resolution.smooth × J.resolution.smooth → ℂ) :=
  LinearMap.pi fun i => C.formAt i.1 i.2

def scalarOrbits (C : MultipletChart Z F) (B : SpinKinematics Z.action) : Prop :=
  ∀ v : V, ∃ (n : ℕ) (w : Fin n → List SpinEntry),
    ∀ a b : J.resolution.smooth, ∃ c : Fin n → ℂ, ∀ g,
      C.point v (Z.action.transform g⁻¹ a) (Z.action.transform g⁻¹ b) =
        ∑ i, spinMonomial (B.matrix g) (w i) * c i

omit [MeasurableSpace Λ] in
include par det in
theorem point_injective : Function.Injective (pointTests C) := by
  intro v w h
  exact point_ext par det (fun i j => congrFun h (i,j))

variable {A : SpinMultiplet C B R}

include par det in
theorem orbit_fields (h : scalarOrbits C B) : A.tensorFields := by
  obtain ⟨L,hL⟩ := (pointTests C).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (point_injective par det))
  intro v
  obtain ⟨n,w,t⟩ := h v
  choose c e using t
  let d (i : Fin n) (ab : J.resolution.smooth × J.resolution.smooth) := c ab.1 ab.2 i
  refine ⟨n,w,fun i => L (d i),fun g => ?_⟩
  have k : pointTests C (A.act g v) = ∑ i, spinMonomial (B.matrix g) (w i) • d i := by
    funext ab
    have u := (A.point g v (Z.action.transform g⁻¹ ab.1) (Z.action.transform g⁻¹ ab.2)).symm
    rw [Z.action.transform_inv,Z.action.transform_inv,e] at u
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,d] using u
  have m := congrArg L k
  rw [← LinearMap.comp_apply,hL,LinearMap.id_apply,map_sum] at m
  simpa only [map_smul] using m

theorem orbit_readings (h : A.tensorFields) : scalarOrbits C B := by
  intro v
  obtain ⟨n,w,x,t⟩ := h v
  refine ⟨n,w,fun i j => ⟨fun a => C.point (x a) i j,fun g => ?_⟩⟩
  rw [A.point g v,Z.action.transform_inv,Z.action.transform_inv,t]
  change C.formAt i j (∑ a, spinMonomial (B.matrix g) (w a) • x a) = _
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

#print axioms XuGap.NativeSchwartz.pointTests
#print axioms XuGap.NativeSchwartz.scalarOrbits
#print axioms XuGap.NativeSchwartz.point_injective
#print axioms XuGap.NativeSchwartz.orbit_fields
#print axioms XuGap.NativeSchwartz.orbit_readings
end XuGap.NativeSchwartz
