import MovingRoot
import MovingResolvent

/-! The observable itself is Borel, including every singular Gram.
No measurable eigenbasis or least positive singular value is assumed. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000


open Set
variable {n m : ℕ}

theorem closed_output (x : Fine n) (S : Set (Fine m)) (hS : IsClosed S) :
    IsClosed {p : (Fine n →L[ℂ] Fine m) × Components m |
      Decomposition p.1 x p.2 ∧ combine p.2 ∈ S} := by
  have hc : Continuous (combine (m := m)) := by unfold combine; fun_prop
  have ha : Continuous (fun B : Fine n →L[ℂ] Fine m => ContinuousLinearMap.adjoint B) :=
    ContinuousLinearMap.adjoint.continuous
  unfold Decomposition
  simp only [setOf_and,setOf_forall]
  refine ((isClosed_iInter fun i => (isClosed_le continuous_const ?_).inter
    (isClosed_eq ?_ ?_)).inter (isClosed_eq ?_ ?_)).inter
    (hS.preimage (hc.comp continuous_snd))
  all_goals fun_prop

theorem measurable_output {Ω : Type*} [MeasurableSpace Ω]
    (B : Ω → Fine n →ₗ[ℂ] Fine m)
    (hB : Measurable fun ω => (B ω).toContinuousLinearMap) :
    Measurable fun ω => (normalized (B ω)).toContinuousLinearMap := by
  haveI : FiniteDimensional ℂ (Fine n →L[ℂ] Fine m) :=
    FiniteDimensional.of_injective
      (ContinuousLinearMap.coeLM ℂ : (Fine n →L[ℂ] Fine m) →ₗ[ℂ] (Fine n →ₗ[ℂ] Fine m))
      ContinuousLinearMap.coe_injective
  haveI : ProperSpace (Fine n →L[ℂ] Fine m) := FiniteDimensional.proper ℂ _
  haveI : ProperSpace (Components m) := FiniteDimensional.proper ℝ _
  apply measurable_operator
  intro x
  apply measurable_of_isClosed
  intro S hS
  have he : (fun ω => normalized (B ω) x) ⁻¹' S =
      (fun ω => (B ω).toContinuousLinearMap) ⁻¹' {C | ∃ u, Decomposition C x u ∧ combine u ∈ S} := by
    ext ω
    constructor
    · intro hx
      obtain ⟨u,hu⟩ := decompose (B ω) x
      exact ⟨u,hu,by rw [← decomposition_value _ _ _ hu]; exact hx⟩
    · rintro ⟨u,hu,hx⟩
      change normalized (B ω) x ∈ S
      rwa [decomposition_value _ _ _ hu]
  rw [he]
  exact hB (exists_closed _ (closed_output x S hS))

#print axioms XuGap.MovingObserver.closed_output
#print axioms XuGap.MovingObserver.measurable_output

end XuGap.MovingObserver
