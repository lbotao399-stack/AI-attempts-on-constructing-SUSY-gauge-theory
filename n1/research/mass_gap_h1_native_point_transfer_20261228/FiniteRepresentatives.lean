import D4Bridge.ComplexShear
import D4Bridge.DoublingSpin
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Finite-dimensional realizations need continuity only along the complex shear, tested by linear functionals. -/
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
variable {A : Λ →* Module.End ℂ V}

def spinFactors (B : SpinKinematics Z.action) (A : Λ →* Module.End ℂ V) : Prop :=
  ∀ g l, B.matrix g = B.matrix l → A g = A l

def continuousShears (B : SpinKinematics Z.action) (A : Λ →* Module.End ℂ V) : Prop :=
  ∀ v : V, ∀ p : Module.Dual ℂ V, Continuous (fun z : ℂ => p (A (upperLift B z) v))

def finiteSpinOrbits (A : Λ →* Module.End ℂ V) : Prop :=
  ∀ v : V, ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧ v ∈ S ∧
    ∀ g : Λ, ∀ x ∈ S, A g x ∈ S

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  {T : Λ →* Module.End ℂ D}

theorem orbit_continuous (c : continuousShears B T) :
    Continuous (fun z : ℂ => LinearMap.toContinuousLinearMap (T (upperLift B z))) := by
  let e := (Module.finBasis ℂ D).equivFun.toContinuousLinearEquiv
  apply continuous_clm_apply.mpr
  intro x
  have b : Continuous (fun z : ℂ => e (T (upperLift B z) x)) :=
    continuous_pi fun i => c x ((LinearMap.proj i).comp e.toLinearEquiv.toLinearMap)
  simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using e.symm.continuous.comp b

theorem finite_vector (fact : spinFactors B T) (c : continuousShears B T)
    (x : D) (L : D →ₗ[ℂ] V) :
    (fun z => L (T (upperLift B z) x)) ∈ shearSeries V := by
  letI := FiniteDimensional.complete ℂ D
  letI : FiniteDimensional ℝ (D →L[ℂ] D) := Module.Finite.trans ℂ _
  let F : Λ → (D →L[ℂ] D) := fun g => LinearMap.toContinuousLinearMap (T g)
  have one : F 1 = 1 := by ext; simp [F]
  have mul (g k : Λ) : F (g*k) = F g * F k := by
    ext u
    simp [F,Module.End.mul_apply]
  have sound (g k : Λ) (e : B.matrix g = B.matrix k) : F g = F k := by
    rw [show F g = LinearMap.toContinuousLinearMap (T g) from rfl,fact g k e]
  let P : (D →L[ℂ] D) →ₗ[ℂ] V :=
    { toFun := fun u => L (u x)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  obtain ⟨s,hs⟩ := doubling_spin B
  apply complex_shear (fun z => F (upperLift B z)) (orbit_continuous c) _ _ (F s) (F s⁻¹) _ _ _ P
  · rw [← one]
    exact sound _ _ (by rw [upper_matrix,upper_identity,map_one])
  · intro z w
    rw [← mul]
    exact sound _ _ (by rw [map_mul,upper_matrix,upper_matrix,upper_matrix,upper_product])
  · rw [← mul,mul_inv_cancel,one]
  · rw [← mul,inv_mul_cancel,one]
  · intro z
    rw [← mul,← mul]
    exact sound _ _ (by rw [hs,upper_matrix])

#print axioms XuGap.NativeSchwartz.spinFactors
#print axioms XuGap.NativeSchwartz.continuousShears
#print axioms XuGap.NativeSchwartz.finiteSpinOrbits
#print axioms XuGap.NativeSchwartz.orbit_continuous
#print axioms XuGap.NativeSchwartz.finite_vector
end XuGap.NativeSchwartz
