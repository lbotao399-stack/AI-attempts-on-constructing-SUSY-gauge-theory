import XuGap.SpinLift
import XuGap.RadialBasis

/-!
# Differentiating the real action on arbitrary point fields

Test against every algebraic linear functional. The topology of an
infinite multiplicity space does not enter.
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
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}
variable (D : TensorLaw P B₀)

theorem LeftSlope.extend {s : Set V} {a : ℂ → V →ₗ[ℂ] ℂ} {b : V →ₗ[ℂ] ℂ}
    (h : ∀ v ∈ s, LeftSlope (fun z => a z v) (b v)) {v : V}
    (hv : v ∈ Submodule.span ℂ s) : LeftSlope (fun z => a z v) (b v) := by
  induction hv using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => simpa using LeftSlope.const 0
  | add _ _ _ _ h₁ h₂ => simp only [map_add]; exact h₁.add h₂
  | smul c _ _ h₁ => simp only [map_smul,smul_eq_mul]; exact h₁.scalar c

include D in
theorem TensorLaw.copy_rate {L : SpinPath} (A : TensorRate L) (k : B₀.L.copy)
    (x : B₀.space k) (f : V →ₗ[ℂ] ℂ) :
    LeftSlope (fun z => f (R.act (B.track L z) (B₀.inject k x)))
      (f (B₀.axis A (B₀.inject k x))) := by
  have hx : x ∈ Submodule.span ℂ (range fun v : WeylPair × WeylPair =>
      spinPairPower (B₀.L.undotted k) (B₀.L.dotted k) v.1 v.2) := by
    rw [spinPair_span]; trivial
  refine LeftSlope.extend (a := fun z => (f.comp (R.act (B.track L z))).comp (B₀.inject k))
    (b := (f.comp (B₀.axis A)).comp (B₀.inject k)) ?_ hx
  rintro _ ⟨⟨u,d⟩,rfl⟩
  exact D.pure_rate A k u d f

include D in
theorem TensorLaw.rate {L : SpinPath} (A : TensorRate L) (v : V) (f : V →ₗ[ℂ] ℂ) :
    LeftSlope (fun z => f (R.act (B.track L z) v)) (f (B₀.axis A v)) := by
  have hv : v ∈ Submodule.span ℂ (range B₀.basis) := by rw [B₀.basis.span_eq]; trivial
  refine LeftSlope.extend (a := fun z => f.comp (R.act (B.track L z)))
    (b := f.comp (B₀.axis A)) ?_ hv
  rintro _ ⟨⟨k,i⟩,rfl⟩
  rw [← B₀.inject_unit]
  exact D.copy_rate A k _ f

include D in
theorem TensorLaw.invariant {L : SpinPath} (A : TensorRate L) {v : V}
    (h : ∀ g, R.act g v = v) : B₀.axis A v = 0 := by
  apply output_ext
  intro f
  have e := D.rate A v f
  simp only [h] at e
  rw [map_zero]
  exact e.unique (LeftSlope.const _)

#print axioms XuGap.LeftSlope.extend
#print axioms XuGap.TensorLaw.copy_rate
#print axioms XuGap.TensorLaw.rate
#print axioms XuGap.TensorLaw.invariant

end XuGap
