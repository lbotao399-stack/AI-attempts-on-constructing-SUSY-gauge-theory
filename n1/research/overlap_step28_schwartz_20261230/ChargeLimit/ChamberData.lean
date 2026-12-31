import ChargeLimit.LatticeCompact

/-! The exact continuity on compact subsets of the chamber needed
to compare countably sampled signed data with a law of sectors. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Ordered
variable {k n : ℕ} {D E : Data} {L : Regulators}

def LocalLinear (D : Data) : Prop :=
  ∀ {k} (l : Fin k → Paper.Field) (n : ℕ),
    ∃ F : LocalMap k n, ∀ f, D.get l f.val = F f

lemma local_form (A : Points k → ℂ) (h : ContinuousOn A (panel k n)) :
    ∃ F : LocalMap k n, ∀ f : localTests k n, (∫ x, f.val x * A x) = F f := by
  let K := panel k n
  have hi (f : 𝓢(Points k,ℂ)) : IntegrableOn (fun x => f x * A x) K :=
    (f.continuous.continuousOn.mul h).integrableOn_compact (panel_compact k n)
  have hb : IntegrableOn (fun x => ‖A x‖) K :=
    h.norm.integrableOn_compact (panel_compact k n)
  let T : 𝓢(Points k,ℂ) →L[ℂ] ℂ := SchwartzMap.mkCLMtoNormedSpace
    (fun f => ∫ x in K, f x * A x)
    (fun f g => by simp only [add_apply,add_mul,integral_add (hi f) (hi g)])
    (fun a f => by simp only [smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]; rfl)
    (by
      refine ⟨{(0,0)},∫ x in K, ‖A x‖,integral_nonneg (fun _ => norm_nonneg _),fun f => ?_⟩
      rw [Finset.sup_singleton,← integral_mul_const]
      exact norm_integral_le_of_norm_le ((show Integrable _ _ from hb).mul_const _)
        (Eventually.of_forall fun x => by
          rw [norm_mul,mul_comm]
          exact mul_le_mul_of_nonneg_left (f.norm_le_seminorm ℂ x) (norm_nonneg _)))
  refine ⟨T.domRestrict (localTests k n),fun f => ?_⟩
  change _ = ∫ x in K, f.val x * A x
  rw [← integral_indicator (panel_compact k n).measurableSet]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      simp only [f.property _ hx,zero_mul])

theorem Regular.localLinear (h : Regular D) : LocalLinear D := by
  intro k l n
  have hc : ContinuousOn (fun x => factor l * D.extension l (euclidean x)) (panel k n) :=
    continuousOn_const.mul ((h.provides l).1.continuousOn.comp euclidean_cont.continuousOn
      (fun x hx => (chamber_iff x).mp (panel_inside k n hx)))
  obtain ⟨F,hF⟩ := local_form _ hc
  refine ⟨F,fun f => ?_⟩
  rw [(h.provides l).2 _ (local_order f),← hF]
  simp only [project,mul_assoc]

lemma continuous_of_bill (A : localTests k n → ℂ) {J : Jets} {M : ℕ}
    (h : ∀ f g, ‖A f - A g‖ ≤ bill J M (f - g)) : Continuous A := by
  apply continuous_iff_continuousAt.mpr
  intro f
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun g => bill J M (g - f)) :=
    (bill_continuous J M).comp (continuous_id.sub continuous_const)
  have ht := hc.tendsto f
  simp only [sub_self,bill_zero] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) (fun g => h g f) ht

theorem Regulators.Converges.localLinear (h : L.Converges) : LocalLinear L.table := by
  intro k l n
  let A := fun f : localTests k n => L.table.get l f.val
  have ht (f : localTests k n) : Tendsto (fun i => L.restrict l n i f) atTop
      (𝓝 (A f)) := h.limit l _ (local_order f)
  obtain ⟨J,M,hF⟩ := ((L.bounds_iff.mp h.bounded) l n).extend
  let T : LocalMap k n := {
    toFun := A
    map_add' := fun f g => tendsto_nhds_unique (ht _) (((ht f).add (ht g)).congr
      (fun i => (map_add (L.restrict l n i) f g).symm))
    map_smul' := fun z f => tendsto_nhds_unique (ht _) (((ht f).const_smul z).congr
      (fun i => (map_smul (L.restrict l n i) z f).symm))
    cont := continuous_of_bill A (J:=J) (M:=M) fun f g =>
      le_of_tendsto ((ht f).sub (ht g)).norm (Eventually.of_forall fun m => by
        rw [← map_sub]
        exact hF _ m) }
  exact ⟨T,fun _ => rfl⟩

theorem agree_samples (h : LocalLinear D) (h' : LocalLinear E)
    (he : ∀ (l : Fin k → Paper.Field) (n i : ℕ),
      D.get l (sampleAt k n i).val = E.get l (sampleAt k n i).val) : Agrees D E k := by
  intro l f hf
  obtain ⟨n,hn⟩ := order_iff_local.mp hf
  obtain ⟨F,hF⟩ := h l n
  obtain ⟨G,hG⟩ := h' l n
  have hh : F = G := by
    apply ContinuousLinearMap.ext
    intro u
    exact (sample_dense k n).induction_on u (isClosed_eq F.continuous G.continuous) fun i =>
      (hF _).symm.trans ((he l n i).trans (hG _))
  exact (hF ⟨f,hn⟩).trans (hh ▸ (hG ⟨f,hn⟩).symm)

end ChargeLimit.Ordered
