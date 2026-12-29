import XuGap.OriginalU05OSWordContraction851
open UniformSpace
namespace XuGap.NativeSchwartz
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℂ V]
def originalU05OSCompletedOperator851 (T : V →ₗ[ℂ] V)
    (hT : ∀ x, ‖T x‖ ≤ ‖x‖) : Completion V →L[ℂ] Completion V := by
  let A : V →L[ℂ] V := T.mkContinuous 1 (fun x => by simpa using hT x)
  have hu : UniformContinuous T := A.uniformContinuous
  let M := Completion.map T
  have hc : Continuous M := Completion.continuous_map
  have hm (x : V) : M (x : Completion V) = (T x : V) :=
    Completion.map_coe hu x
  let L : Completion V →ₗ[ℂ] Completion V :=
    { toFun := M
      map_add' := fun x y => Completion.induction_on₂ x y
        (isClosed_eq (by fun_prop) (by fun_prop)) (fun a b => by
          rw [←Completion.coe_add,hm,T.map_add,Completion.coe_add,hm,hm])
      map_smul' := fun r x => Completion.induction_on x
        (isClosed_eq (by fun_prop) (by fun_prop)) (fun a => by
          rw [←Completion.coe_smul,hm,T.map_smul,Completion.coe_smul,hm]; rfl) }
  exact ⟨L,hc⟩
theorem originalU05OSCompletedOperator_coe851 (T : V →ₗ[ℂ] V)
    (hT : ∀ x, ‖T x‖ ≤ ‖x‖) (x : V) :
    originalU05OSCompletedOperator851 T hT (x : Completion V) = (T x : V) := by
  apply Completion.map_coe
  let A : V →L[ℂ] V := T.mkContinuous 1 (fun x => by simpa using hT x)
  exact A.uniformContinuous
theorem originalU05OSCompletedOperator_bound851 (T : V →ₗ[ℂ] V)
    (hT : ∀ x, ‖T x‖ ≤ ‖x‖) (x : Completion V) :
    ‖originalU05OSCompletedOperator851 T hT x‖ ≤ ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) continuous_norm
  | ih a => simpa only [originalU05OSCompletedOperator_coe851,Completion.norm_coe] using hT a
#print axioms originalU05OSCompletedOperator851
#print axioms originalU05OSCompletedOperator_coe851
#print axioms originalU05OSCompletedOperator_bound851
end
end XuGap.NativeSchwartz
