import LocalBounds.SpectralLink

/-!
# Transport of scalar multipliers between two spectral realizations

One needs only a bounded linear read intertwining the Borel projections.
The read can have kernel and need not be onto. Even unbounded scalar
multipliers are transported on their actual domain of application.
-/
noncomputable section
open Filter Topology Set MeasureTheory Classical
open scoped InnerProductSpace
namespace XuGap
open Spectral Compose

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000
variable {H X Z B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace X] {η : Measure X} {S : Model H η}
    [MeasurableSpace Z] {μ : Measure Z} [NormedAddCommGroup B] [NormedSpace ℂ B]

theorem Compose.lp_sum {I : Type*} (W : H →L[ℂ] Lp B 2 μ)
    (F : I → H) (s : Finset I) :
    ∀ᵐ a ∂μ, W (∑ i ∈ s, F i) a = ∑ i ∈ s, W (F i) a := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,map_zero]
    filter_upwards [Lp.coeFn_zero B 2 μ] with a h
    rw [h,Finset.sum_empty]
    rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,map_add]
    filter_upwards [ih,Lp.coeFn_add (W (F i)) (W (∑ k ∈ s, F k))] with a h k
    rw [k,Pi.add_apply,h,Finset.sum_insert hi]

theorem Compose.ae_limit {F : ℕ → H} {v : H} (W : H →L[ℂ] Lp B 2 μ)
    (lim : Tendsto F atTop (𝓝 v)) {u : Z → B}
    (read : ∀ᵐ z ∂μ, Tendsto (fun n => W (F n) z) atTop (𝓝 (u z))) :
    ∀ᵐ z ∂μ, W v z = u z := by
  obtain ⟨n,hn,h⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((W.continuous.tendsto v).comp lim)).exists_seq_tendsto_ae
  filter_upwards [h,read] with z a b
  exact tendsto_nhds_unique a (b.comp hn.tendsto_atTop)

/-- The only compatibility required of another chart is on sharp sets. -/
def Compose.intertwines (S : Model H η) (W : H →L[ℂ] Lp B 2 μ) (k : Z → Four) : Prop :=
  ∀ K : Set Four, MeasurableSet K → ∀ v : H, ∀ᵐ z ∂μ,
    W (S.proj K v) z = if k z ∈ K then W v z else 0

private def simple_read (S : Model H η) (v : H) (f : SimpleFunc Four ℂ) : H :=
  ∑ c ∈ f.range, c • S.proj (f ⁻¹' {c}) v

private theorem simple_value {W : H →L[ℂ] Lp B 2 μ} {k : Z → Four}
    (link : intertwines S W k) (v : H) (f : SimpleFunc Four ℂ) :
    ∀ᵐ z ∂μ, W (simple_read S v f) z = f (k z) • W v z := by
  let F (c : ℂ) := c • S.proj (f ⁻¹' {c}) v
  have h : ∀ᵐ z ∂μ, ∀ c ∈ f.range, W (F c) z = if f (k z) = c then c • W v z else 0 := by
    apply (eventually_all_finset _).mpr
    intro c _
    unfold F
    rw [map_smul]
    filter_upwards [link _ (f.measurableSet_preimage {c}) v,
      Lp.coeFn_smul c (W (S.proj (f ⁻¹' {c}) v))] with z a b
    rw [b,Pi.smul_apply,a]
    by_cases e : f (k z) = c <;> simp [e]
  filter_upwards [lp_sum W F f.range,h] with z a b
  refine a.trans ((Finset.sum_congr rfl b).trans ?_)
  rw [Finset.sum_ite_eq,if_pos (f.mem_range_self _)]

private theorem square (S : Model H η) (v : H) :
    ‖v‖^2 = ∫ a, ‖S.W v a‖^2 ∂η := by
  rw [← S.W.norm_map v,← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def,
    ← integral_re (L2.integrable_inner _ _)]
  simp only [inner_self_eq_norm_sq]

private theorem simple_limit {v w : H} {f : Four → ℂ} (hf : Measurable f)
    (diag : ∀ᵐ a ∂η, S.W w a = f (S.k a) * S.W v a) :
    Tendsto (fun n => simple_read S v
      (SimpleFunc.approxOn f hf univ 0 (mem_univ _) n)) atTop (𝓝 w) := by
  let s := SimpleFunc.approxOn f hf univ 0 (mem_univ _)
  let x (n : ℕ) := simple_read S v (s n)
  have link : intertwines S S.W.toLinearIsometry.toContinuousLinearMap S.k :=
    fun _ h v => S.proj_apply h v
  have read (n : ℕ) : ∀ᵐ a ∂η,
      S.W (x n - w) a = (s n (S.k a) - f (S.k a)) * S.W v a := by
    rw [map_sub]
    filter_upwards [simple_value link v (s n),diag,Lp.coeFn_sub (S.W (x n)) (S.W w)] with a h b c
    change S.W (x n) a = s n (S.k a) * S.W v a at h
    rw [c,Pi.sub_apply,b,h,sub_mul]
  have ht : Tendsto (fun n => ∫ a, ‖S.W (x n - w) a‖^2 ∂η) atTop
      (𝓝 (∫ _ : X, (0:ℝ) ∂η)) := by
    refine tendsto_integral_of_dominated_convergence (fun a => ‖S.W w a‖^2)
      (fun n => (Lp.memLp (S.W (x n - w))).norm.integrable_sq.aestronglyMeasurable)
      (Lp.memLp (S.W w)).norm.integrable_sq ?_ ?_
    · intro n
      filter_upwards [read n,diag] with a ha hb
      rw [ha,hb,Real.norm_of_nonneg (sq_nonneg _),norm_mul,norm_mul]
      apply pow_le_pow_left₀ (by positivity) _ 2
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have e := SimpleFunc.edist_approxOn_le hf (mem_univ (0:ℂ)) (S.k a) n
      rw [edist_dist,edist_dist,ENNReal.ofReal_le_ofReal_iff (dist_nonneg),
        dist_eq_norm,dist_zero_left] at e
      exact e
    · filter_upwards [ae_all_iff.mpr read] with a h
      simp_rw [h]
      have t : Tendsto (fun n => s n (S.k a)) atTop (𝓝 (f (S.k a))) :=
        SimpleFunc.tendsto_approxOn hf (mem_univ (0:ℂ)) (subset_closure (mem_univ _))
      simpa using (((t.sub (tendsto_const_nhds (x := f (S.k a)))).mul
        (tendsto_const_nhds (x := S.W v a))).norm.pow 2)
  simp_rw [← square S,integral_zero] at ht
  have h := (Real.continuous_sqrt.tendsto _).comp ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using h

theorem Compose.transport {W : H →L[ℂ] Lp B 2 μ} {k : Z → Four}
    (link : intertwines S W k) {f : Four → ℂ} (hf : Measurable f)
    {v w : H} (diag : ∀ᵐ a ∂η, S.W w a = f (S.k a) * S.W v a) :
    ∀ᵐ z ∂μ, W w z = f (k z) • W v z := by
  refine ae_limit W (simple_limit hf diag) ?_
  let s := SimpleFunc.approxOn f hf univ 0 (mem_univ _)
  filter_upwards [ae_all_iff.mpr (fun n => simple_value link v (s n))] with z h
  change Tendsto (fun n => W (simple_read S v (s n)) z) atTop _
  simp_rw [h]
  exact (SimpleFunc.tendsto_approxOn hf (mem_univ (0:ℂ)) (subset_closure (mem_univ (f (k z))))).smul
    tendsto_const_nhds

#print axioms XuGap.Compose.lp_sum
#print axioms XuGap.Compose.ae_limit
#print axioms XuGap.Compose.transport
end XuGap
