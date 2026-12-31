import ChargeLimit.FixedSpace

/-! The projection is in the closed convex hull of the translation orbit.
Taking a minimum works even in nonseparable Hilbert spaces. -/
noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Spectral.Rep

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : Rep H)

def hull (x : H) : Set H := convexHull ℝ (Set.range fun a => R.U a x)

omit [CompleteSpace H] in
lemma hull_shift (x : H) (a : X) {v : H} (hv : v ∈ R.hull x) : R.U a v ∈ R.hull x := by
  apply mem_convexHull_iff.mp hv ((R.U a) ⁻¹' R.hull x)
  · rintro _ ⟨b,rfl⟩
    exact subset_convexHull ℝ _ ⟨a+b,R.add a b x⟩
  · exact (convex_convexHull ℝ _).linear_preimage ((R.op a).restrictScalars ℝ).toLinearMap

lemma hull_P (x : H) {v : H} (hv : v ∈ R.hull x) : R.P v = R.P x := by
  apply mem_convexHull_iff.mp hv {w | R.P w = R.P x}
  · rintro _ ⟨b,rfl⟩
    exact R.P_shift b x
  · exact (convex_singleton (R.P x)).linear_preimage (R.P.restrictScalars ℝ).toLinearMap

theorem P_mem (x : H) : (R.P x : H) ∈ closure (R.hull x) := by
  letI := InnerProductSpace.rclikeToReal ℂ H
  have hc : Convex ℝ (closure (R.hull x)) := (convex_convexHull ℝ _).closure
  have hn : (closure (R.hull x)).Nonempty :=
    ⟨R.U 0 x,subset_closure (subset_convexHull ℝ _ ⟨0,rfl⟩)⟩
  obtain ⟨v,hv,hm⟩ := exists_norm_eq_iInf_of_complete_convex hn isClosed_closure.isComplete hc 0
  have hf : v ∈ R.fixedSpace := by
    intro a
    have he : R.U a v ∈ closure (R.hull x) :=
      (closure_minimal (t:=((R.U a) ⁻¹' closure (R.hull x)))
        (fun _ hu => subset_closure (R.hull_shift x a hu))
        (isClosed_closure.preimage (R.U a).continuous)) hv
    have hb := (norm_eq_iInf_iff_real_inner_le_zero hc hv).mp hm _ he
    rw [zero_sub,inner_neg_left,inner_sub_right] at hb
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    refine le_antisymm ?_ (sq_nonneg _)
    rw [← real_inner_self_eq_norm_sq,real_inner_sub_sub_self,real_inner_comm v (R.U a v),
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,LinearIsometryEquiv.norm_map]
    rw [real_inner_self_eq_norm_sq] at hb
    linarith
  have hp : R.P v = R.P x :=
    closure_minimal (fun w hw => R.hull_P x hw) (isClosed_eq R.P.continuous continuous_const) hv
  rw [← hp]
  change R.fixedSpace.starProjection v ∈ _
  rwa [Submodule.starProjection_eq_self_iff.mpr hf]

end ChargeLimit.Spectral.Rep
