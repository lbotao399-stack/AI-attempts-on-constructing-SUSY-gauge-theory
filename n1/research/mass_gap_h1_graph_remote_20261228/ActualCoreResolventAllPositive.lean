import XuGap.GraphResolvent
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D : Submodule ℂ H} {N A : Module.End ℂ D} {t u : ℝ} {R : H →L[ℂ] H}

set_option maxHeartbeats 1000000 in
theorem actualCoreInverse_dense_down (r : CoreInverse A t R) (a : CoreSkew A)
    (hu : 0 < u) (hut : u ≤ t) :
    DenseRange fun x : D => (corePencil A u x:H) := by
  let V := LinearMap.range (D.subtype.comp (corePencil A u))
  change Dense (V : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← Submodule.orthogonal_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro y hy
  have hy' (x : D) : ⟪(corePencil A u x:H),y⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hy _ (V.le_topologicalClosure ⟨x,rfl⟩)
  have hz (z : H) : ⟪z+((u-t:ℝ):ℂ) • R z,y⟫_ℂ = 0 := by
    refine r.dense.induction_on (p:=fun z => ⟪z+((u-t:ℝ):ℂ) • R z,y⟫_ℂ=0) z
      (isClosed_eq (by fun_prop) continuous_const) (fun x => ?_)
    dsimp only
    rw [r.inverse]
    have h : (corePencil A t x:H)+((u-t:ℝ):ℂ) • (x:H) = corePencil A u x := by
      simp only [corePencil,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
        Submodule.coe_add,Submodule.coe_smul,Complex.ofReal_sub]
      module
    rw [h]
    exact hy' x
  have hy0 := hz y
  rw [inner_add_left] at hy0
  have heq := congrArg Complex.re hy0
  rw [Complex.add_re,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul] at heq
  have hs : (⟪y,y⟫_ℂ).re = ‖y‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) y
  rw [hs,Complex.zero_re] at heq
  have heq' : ‖y‖^2 = (t-u)*(⟪R y,y⟫_ℂ).re := by linarith
  have hy2 : ‖y‖^2 ≤ (t-u)*‖R y‖*‖y‖ := by
    rw [heq',mul_assoc]
    exact mul_le_mul_of_nonneg_left (show (⟪R y,y⟫_ℂ).re ≤ ‖R y‖*‖y‖ from re_inner_le_norm (𝕜:=ℂ) _ _) (sub_nonneg.mpr hut)
  have hnorm : ‖y‖ = 0 := by
    by_contra hn0
    have hnpos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn0)
    have h1 := mul_le_mul_of_nonneg_left hy2 r.pos.le
    have h2 := mul_le_mul_of_nonneg_left (r.le a y)
      (mul_nonneg (sub_nonneg.mpr hut) (norm_nonneg y))
    have h3 : t*‖y‖^2 ≤ (t-u)*‖y‖^2 := by
      calc
        _ ≤ t*((t-u)*‖R y‖*‖y‖) := h1
        _ = (t-u)*‖y‖*(t*‖R y‖) := by ring
        _ ≤ (t-u)*‖y‖*‖y‖ := h2
        _ = _ := by ring
    have h4 := (mul_le_mul_right (sq_pos_of_pos hnpos)).mp h3
    linarith

  change y = 0
  exact norm_eq_zero.mp hnorm

theorem actualEnergyRegular_resolvent (a : PowerCore N) (h : EnergyRegular N A)
    (s : CoreSkew A) (u : ℝ) (hu : 0 < u) :
    ∃ R : H →L[ℂ] H, CoreInverse A u R ∧
      CoreInverse (-A) u (ContinuousLinearMap.adjoint R) := by
  obtain ⟨t,ht,hd1,hd2⟩ :=
    ((eventually_ge_atTop u).and ((h.dense a s 0).and (h.neg.dense a s.neg 0))).exists
  have ht0 := hu.trans_le ht
  have d1 : DenseRange fun x : D => (corePencil A t x:H) := by
    simpa only [pow_zero,Module.End.one_apply] using hd1
  have d2 : DenseRange fun x : D => (corePencil (-A) t x:H) := by
    simpa only [pow_zero,Module.End.one_apply] using hd2
  obtain ⟨R,r⟩ := s.inverse ht0 d1
  obtain ⟨Q,q⟩ := s.inverse hu (actualCoreInverse_dense_down r s hu ht)
  have d := actualCoreInverse_dense_down (r.adjoint s d2) s.neg hu ht
  exact ⟨Q,q,q.adjoint s d⟩

#print axioms XuGap.actualCoreInverse_dense_down
#print axioms XuGap.actualEnergyRegular_resolvent
end XuGap
