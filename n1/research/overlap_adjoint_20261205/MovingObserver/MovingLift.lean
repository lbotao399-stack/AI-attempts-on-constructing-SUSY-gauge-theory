import MovingOutput

/-! A canonical output coefficient with the original row norm of the
new reading. Earlier products are fixed exactly, on both branches. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open LinearMap
variable {n m : ℕ} (B : Fine n →ₗ[ℂ] Fine m)

variable {U : Config n} [NeZero n] {r a : ℝ} {F : Fine n →ₗ[ℂ] Fine n}

theorem canonical_lift (hF : Readable U B r a F) (x : Fine n) :
    adjoint (normalized B) (normalized B (F x)) = F x ∧
      ‖normalized B (F x)‖ = ‖F x‖ := by
  obtain ⟨y,hy,_⟩ := hF.2.1 x
  have hz : invisible B (F x) = 0 := by
    let z := invisible B (F x)
    have he := invis_inner B (F x) z (invis_zero B _)
    have ho : ⟪z,F x⟫_ℂ = 0 := by
      rw [← hy,adjoint_inner_right,(normalized_zero_iff B z).mpr (invis_zero B _),
        inner_zero_left]
    exact inner_self_eq_zero.mp (he.trans ho)
  have he := split_norm B (F x)
  rw [hz,norm_zero] at he
  rw [invis_apply] at hz
  exact ⟨(sub_eq_zero.mp hz).symm,
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)⟩

theorem canonical_retained (hF : Readable U B r a F) {l : ℕ}
    (D : Fine m →ₗ[ℂ] Fine l) (x : Fine l) :
    F (adjoint (D.comp B) x) = adjoint (D.comp B) x :=
  hF.1 _ (earlier B D x)

omit [NeZero n] in
theorem measurable_lift {Ω : Type*} [MeasurableSpace Ω]
    (C : Ω → Fine n →ₗ[ℂ] Fine m) (R : Ω → Fine n →ₗ[ℂ] Fine n)
    (hC : Measurable fun ω => (C ω).toContinuousLinearMap)
    (hR : Measurable fun ω => (R ω).toContinuousLinearMap) :
    Measurable fun ω => ((normalized (C ω)).comp (R ω)).toContinuousLinearMap := by
  have hc : Continuous (fun p : (Fine n →L[ℂ] Fine m) × Fine n => p.1 p.2) := by fun_prop
  apply measurable_operator
  intro x
  exact hc.measurable.comp ((measurable_output C hC).prodMk (hR.apply_continuousLinearMap x))

#print axioms XuGap.MovingObserver.canonical_lift
#print axioms XuGap.MovingObserver.canonical_retained
#print axioms XuGap.MovingObserver.measurable_lift

end XuGap.MovingObserver
