import ChargeLimit.VacuumMaps

/-! Separate continuity for operator-valued insertions can be
verified on dense test bras, even when the invariant space is
infinite dimensional. The conclusion is in the operator norm. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Vacua
open Physical
variable {T : QuantumTheory} (W : SectorBase T)

lemma op_bound (A : Fixed W →L[ℂ] T.H) {r : ℝ} (hr : 0 ≤ r) :
    ‖A‖ ≤ r ↔ ∀ (x : Fixed W) (p : T.domain),
      ‖⟪A x,(p:T.H)⟫_ℂ‖ ≤ r * ‖x‖ * ‖(p:T.H)‖ := by
  constructor
  · intro h x p
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((A.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _))
  intro h
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  by_cases hx : A x = 0
  · simpa only [hx,norm_zero] using mul_nonneg hr (norm_nonneg x)
  have he : ∀ y : T.H, ‖⟪A x,y⟫_ℂ‖ ≤ r * ‖x‖ * ‖y‖ :=
    fun y => closure_minimal (s:=(T.domain : Set T.H))
      (t:={p : T.H | ‖⟪A x,p⟫_ℂ‖ ≤ r * ‖x‖ * ‖p‖}) (fun p hp => h x ⟨p,hp⟩)
      (isClosed_le (continuous_const.inner continuous_id).norm
        (continuous_const.mul continuous_norm)) (domain_dense W y)
  have hh := he (A x)
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _),sq] at hh
  exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hx)

lemma continuous_of_norm_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : Test →ₗ[ℂ] E) (hc : Continuous fun f => ‖A f‖) : Continuous A := by
  rw [continuous_iff_continuousAt]
  intro f
  suffices ht : Tendsto (fun g => ‖A g - A f‖) (𝓝 f) (𝓝 0) from
    tendsto_iff_norm_sub_tendsto_zero.mpr ht
  simp_rw [← map_sub]
  have he := (hc.comp (continuous_id.sub (continuous_const (y:=f)))).tendsto f
  simpa only [Function.comp_def,Pi.sub_apply,id_eq,sub_self,map_zero,norm_zero] using he

theorem op_continuous (A : Test →ₗ[ℂ] (Fixed W →L[ℂ] T.H))
    (h : ∀ (x : Fixed W) (p : T.domain), Continuous fun f => ⟪A f x,(p:T.H)⟫_ℂ) :
    Continuous A := by
  letI := XuGap.NativeSchwartz.test_barrelled X
  let q := (normSeminorm ℂ (Fixed W →L[ℂ] T.H)).comp A
  have hl : LowerSemicontinuous q := by
    apply lowerSemicontinuous_iff_isClosed_preimage.mpr
    intro r
    by_cases hr : 0 ≤ r
    · change IsClosed {f | ‖A f‖ ≤ r}
      simp_rw [op_bound W _ hr, Set.setOf_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun p =>
        isClosed_le (h x p).norm continuous_const
    have he : q ⁻¹' Set.Iic r = ∅ :=
      Set.eq_empty_of_forall_notMem fun f hf => hr ((apply_nonneg q f).trans hf)
    rw [he]
    exact isClosed_empty
  have hc : Continuous fun f => ‖A f‖ := q.continuous_of_lowerSemicontinuous hl
  exact continuous_of_norm_test (E:=Fixed W →L[ℂ] T.H) A hc

end ChargeLimit.Vacua
