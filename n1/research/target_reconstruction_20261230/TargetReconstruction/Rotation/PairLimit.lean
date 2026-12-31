import TargetReconstruction.Rotation.PairBase

/-! # The zero atom and limits on rays -/

namespace TargetReconstruction.Rotation.Pair
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}

def Limit (f : Space → ℂ) (z : ℂ) :=
  ∀ p : ℝ → Space, (∀ t, p t 3 = t) → Tendsto (fun t => f (p t)) atTop (𝓝 z)

lemma nz {x : Space} (h : 0 < x 3) : x ≠ 0 := by
  rintro rfl; simp at h

lemma Limit.unique {f : Space → ℂ} {c d : ℂ} (hc : Limit f c) (hd : Limit f d) :
    c = d := tendsto_nhds_unique (hc _ ax) (hd _ ax)

lemma splitAtom {f : Space → ℂ} {s : ℝ} (hf : Spectral f s) :
    ∃ z, Limit f z ∧ Spectral (fun x => f x - z) s := by
  obtain ⟨m,hfin,hm,he⟩ := hf
  let z : ℂ := ∫ _ in ({0} : Set Space), (1 : ℂ) ∂m
  let μ := m.restrict ({0} : Set Space)ᶜ
  have hμ : μ (ConeAt 3)ᶜ = 0 := le_zero_iff.mp ((Measure.restrict_le_self _).trans_eq hm)
  have e (x : Space) (hx : s ≤ x 3) :
      f x - z = ∫ q, weight 3 (x 3 - s) x q ∂μ := by
    have d : ∫ q in ({0} : Set Space), weight 3 (x 3 - s) x q ∂m = z := by
      apply setIntegral_congr_fun (measurableSet_singleton _)
      intro q hq
      rw [Set.mem_singleton_iff.mp hq]
      simp [weight]
    rw [he x hx, ← integral_add_compl (measurableSet_singleton (0 : Space))
      (wi hm (sub_nonneg.mpr hx) x), d, add_sub_cancel_left]
  refine ⟨z,?_,μ,inferInstance,hμ,e⟩
  intro p hp
  have ht : Tendsto (fun t : ℝ => ∫ q, weight 3 (p t 3 - s) (p t) q ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero Space ℂ (μ := μ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    · exact Eventually.of_forall fun _ => by unfold weight; fun_prop
    · filter_upwards [eventually_ge_atTop s] with t ht
      exact (cone_ae hμ).mono fun q hq => wb (by rw [hp]; linarith) _ hq
    · exact integrable_const _
    · filter_upwards [cone_ae hμ, ae_restrict_mem (μ := m)
        (measurableSet_singleton (0 : Space)).compl] with q hq hn
      have pos : 0 < q 3 := by
        by_contra! hq'
        apply hn
        change q = 0
        ext i
        exact abs_nonpos_iff.mp ((cone_coord hq i).trans hq')
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [wn, hp, sub_eq_add_neg]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_atTop_add_const_right atTop (-s) tendsto_id).atTop_mul_const pos)
  have eq : (fun t => f (p t) - z) =ᶠ[atTop]
      fun t => ∫ q, weight 3 (p t 3 - s) (p t) q ∂μ := by
    filter_upwards [eventually_ge_atTop s] with t ht
    exact e _ (by rwa [hp])
  simpa using (ht.congr' eq.symm).add_const z

def left (G : Points V) (x : Space) (v : V) : V →ₗ[ℂ] ℂ where
  toFun u := G 2 ![x,0] ![u,v]
  map_add' u w := by
    have e (a : V) : Function.update ![u,v] 0 a = ![a,v] := by
      funext i; fin_cases i <;> simp
    simpa only [e, RingHom.id_apply] using (G 2 ![x,0]).map_update_add ![u,v] 0 u w
  map_smul' c u := by
    have e (a : V) : Function.update ![u,v] 0 a = ![a,v] := by
      funext i; fin_cases i <;> simp
    simpa only [e, RingHom.id_apply] using (G 2 ![x,0]).map_update_smul ![u,v] 0 c u

def right (G : Points V) (x : Space) (u : V) : V →ₗ[ℂ] ℂ where
  toFun v := G 2 ![x,0] ![u,v]
  map_add' v w := by
    have e (a : V) : Function.update ![u,v] 1 a = ![u,a] := by
      funext i; fin_cases i <;> simp
    simpa only [e, RingHom.id_apply] using (G 2 ![x,0]).map_update_add ![u,v] 1 v w
  map_smul' c v := by
    have e (a : V) : Function.update ![u,v] 1 a = ![u,a] := by
      funext i; fin_cases i <;> simp
    simpa only [e, RingHom.id_apply] using (G 2 ![x,0]).map_update_smul ![u,v] 1 c v

lemma ln {u w : V} (h : IsNull G (u - w)) {x : Space} (hx : x ≠ 0) (v : V) :
    G 2 ![x,0] ![u,v] = G 2 ![x,0] ![w,v] := by
  apply sub_eq_zero.mp
  change left G x v u - left G x v w = 0
  rw [← map_sub]
  have d := h 2 0 ![u,v] _ (inj hx)
  rw [show Function.update ![u,v] 0 (u-w) = ![u-w,v] by funext i; fin_cases i <;> simp] at d
  exact d

lemma rn {v w : V} (h : IsNull G (v - w)) {x : Space} (hx : x ≠ 0) (u : V) :
    G 2 ![x,0] ![u,v] = G 2 ![x,0] ![u,w] := by
  apply sub_eq_zero.mp
  change right G x u v - right G x u w = 0
  rw [← map_sub]
  have d := h 2 1 ![u,v] _ (inj hx)
  rw [show Function.update ![u,v] 1 (v-w) = ![u,v-w] by funext i; fin_cases i <;> simp] at d
  exact d

lemma expand (o : Ops V) (G : Points V) (u v : V) (a : ℂ) (x : Space) :
    kernel o G (u + a • v) (u + a • v) x =
      kernel o G u u x + a * kernel o G u v x +
      conj a * (kernel o G v u x + a * kernel o G v v x) := by
  change left G x _ (o.star _) = _
  rw [map_add, map_smulₛₗ, map_add, map_smul, smul_eq_mul]
  change right G x _ (u + a • v) + _ * right G x _ (u + a • v) = _
  rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

lemma crossLimit (h : PointSpectral) (ha : RightAngles o G) (hc : EuclideanCone o G)
    (u v : V) : ∃ z, Limit (kernel o G u v) z := by
  choose d hd _ using fun w : V => splitAtom (single h ha hc w zero_lt_one)
  refine ⟨((d (u + (1 : ℂ) • v) - d u - d v) -
    I * (d (u + I • v) - d u - d v)) / 2, ?_⟩
  intro p hp
  have lim (a : ℂ) := ((hd (u + a • v) p hp).sub (hd u p hp)).sub (hd v p hp)
  apply (((lim 1).sub ((lim I).const_mul I)).div_const 2).congr'
  filter_upwards with t
  simp only [expand, map_one, conj_I]
  linear_combination (kernel o G v u (p t) / 2 + I * kernel o G v v (p t) / 2 -
    kernel o G u v (p t) / 2) * I_sq

end
end TargetReconstruction.Rotation.Pair
