import XuGap.EvenSpinLaw
import XuGap.AxialTransform

/-!
# The vector power from the common spin and spacetime action
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable {u y : WeylPair} {T : SpinFrame Z u y} {j : ℝ} {s f : V}

theorem SpinFrame.component.scale (h : T.component C j s f) (c : ℂ) :
    T.component C j (c • s) (c • f) := by
  intro E i l
  rw [C.point_scale,C.point_scale,h E,mul_left_comm]

theorem PointMultiplet.axial_scale (F : PointMultiplet Z.fields.susy V τ)
    (c : ℂ) (u : WeylPair) :
    F.axialState (c • u,conj (c • u)) = (c * conj c) • F.axialState (u,conj u) := by
  have e : conj (c • u) = conj c • conj u := by ext k; simp
  rw [e,axialState,axialState]
  simp only [map_smul,LinearMap.smul_apply,smul_smul,mul_comm]

def MultipletChart.axialFrames (C : MultipletChart Z F) : Prop :=
  ∀ u, spinRay u 0 = 1 →
    ∃ (y : WeylPair) (T : SpinFrame Z u y),
      T.component C 1 (F.axialState (u,conj u)) (F.axialState (y,conj y))

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}

theorem MultipletChart.axial_frames (a : C.axialCovariance B)
    (d : ∀ u, spinRay u 0 = 1 → ∃ (y : WeylPair) (T : SpinFrame Z u y),
      ∀ E : GapScale, B.matrix (T.boost E).g u = (boostFactor E (1/2))⁻¹ • y) :
    C.axialFrames := by
  intro w hw
  obtain ⟨t,U,e⟩ := d w hw
  refine ⟨t,U,fun E i l => ?_⟩
  have k := a (U.boost E).g (w,conj w) i l
  have b : B.row (U.boost E).g (w,conj w) =
      ((boostFactor E (1/2))⁻¹ • t,conj ((boostFactor E (1/2))⁻¹ • t)) := by
    simp only [SpinKinematics.row,dottedMap,LinearMap.coe_mk,AddHom.coe_mk,
      starRingEnd_self_apply,e]
  have r : (boostFactor E (1/2))⁻¹ * conj (boostFactor E (1/2))⁻¹ =
      (boostFactor E 1)⁻¹ := by
    rw [map_inv₀,boostFactor_conj,← mul_inv,← boostFactor_add]
    norm_num
  rw [b,F.axial_scale,r,C.point_scale] at k
  rw [k,mul_inv_cancel_left₀ (boostFactor_ne _ _)]

#print axioms XuGap.SpinFrame.component.scale
#print axioms XuGap.PointMultiplet.axial_scale
#print axioms XuGap.MultipletChart.axial_frames

end XuGap
