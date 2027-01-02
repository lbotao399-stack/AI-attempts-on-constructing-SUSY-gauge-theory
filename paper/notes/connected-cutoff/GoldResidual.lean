import GoldAgreement

/-! Only the first retained representative needs a uniform budget to replace
its normalized vacuum. The residual integral uses the second law. -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section

variable {a : Side} {D M : ℝ}

private theorem retained_mul_integrable (g h : C(GaugeField (a*2),ℂ)) :
    Integrable (fun s => g (readLinks s) * h (readLinks s)) (city _) :=
  Integrable.of_bound ((g*h).measurable.comp (read_links_preserve a).measurable).aestronglyMeasurable
    ‖g*h‖ (ae_of_all _ fun _ => (g*h).norm_coe_le_norm _)

theorem retained_residual
    (z w f g : ℕ → C(GaugeField (a*2),ℂ))
    (hz : ∀ᶠ n in atTop, z n ∈ retainedVacua a D)
    (hw : ∀ᶠ n in atTop, w n ∈ retainedVacua a D)
    (hf : ∀ᶠ n in atTop, f n ∈ retainedTests a D M)
    (h : ∀ t : C(GaugeField (a*2),ℂ), Tendsto
      (fun n => ∫ s, (z n (readLinks s) - w n (readLinks s)) * t (readLinks s) ∂city _)
      atTop (𝓝 0)) :
    Tendsto (fun n =>
      ((∫ s, z n (readLinks s) * f n (readLinks s) ∂city _) -
       (∫ s, w n (readLinks s) * g n (readLinks s) ∂city _)) -
      ∫ s, w n (readLinks s) * (f n (readLinks s) - g n (readLinks s)) ∂city _)
      atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := (retainedTests_compact a D M).2.isBounded.exists_norm_le
  refine (retained_vacuum_moving z w hz hw h f (C:=C)
    (hf.mono fun n hn => hC _ hn)).congr' ?_
  refine Eventually.of_forall fun n => ?_
  dsimp only
  simp_rw [sub_mul,mul_sub]
  rw [integral_sub (retained_mul_integrable (z n) _) (retained_mul_integrable (w n) _),
    integral_sub (retained_mul_integrable (w n) _) (retained_mul_integrable (w n) _)]
  ring

/-- It suffices to check the scalar error on every possible joint limit.
The two column limits may differ by a function of zero mean for the
limiting vacuum. -/
theorem retained_residual_criterion
    (w f g : ℕ → C(GaugeField (a*2),ℂ))
    (hw : ∀ᶠ n in atTop, w n ∈ retainedVacua a D)
    (hf : ∀ᶠ n in atTop, f n ∈ retainedTests a D M)
    (hg : ∀ᶠ n in atTop, g n ∈ retainedTests a D M) :
    Tendsto (fun n => ∫ s, w n (readLinks s) * (f n (readLinks s) - g n (readLinks s)) ∂city _)
      atTop (𝓝 0) ↔
    ∀ (φ : ℕ → ℕ), StrictMono φ →
      ∀ W ∈ retainedVacua a D, ∀ F ∈ retainedTests a D M, ∀ G ∈ retainedTests a D M,
        Tendsto (w ∘ φ) atTop (𝓝 W) → Tendsto (f ∘ φ) atTop (𝓝 F) →
        Tendsto (g ∘ φ) atTop (𝓝 G) →
        (∫ s, W (readLinks s) * (F (readLinks s) - G (readLinks s)) ∂city _) = 0 := by
  let X := C(GaugeField (a*2),ℂ)
  let J := fun p : X × X × X =>
    ∫ s, p.1 (readLinks s) * (p.2.1 (readLinks s) - p.2.2 (readLinks s)) ∂city _
  have hc : Continuous J := (retained_integral_continuous a).comp
    (continuous_fst.mul ((continuous_fst.comp continuous_snd).sub
      (continuous_snd.comp continuous_snd)))
  let u := fun n => (w n,f n,g n)
  change Tendsto (J ∘ u) atTop (𝓝 0) ↔ _
  constructor
  · intro hl φ hφ W _ F _ G _ hv hu ht
    have hp : Tendsto (u ∘ φ) atTop (𝓝 (W,F,G)) := hv.prodMk_nhds (hu.prodMk_nhds ht)
    exact tendsto_nhds_unique ((hc.tendsto _).comp hp) (hl.comp hφ.tendsto_atTop)
  · intro hlim
    have ht := (retainedTests_compact a D M).2
    have hK := (retainedVacua_compact a D).2.prod (ht.prod ht)
    have hu : ∀ᶠ n in atTop,
        u n ∈ (retainedVacua a D ×ˢ (retainedTests a D M ×ˢ retainedTests a D M)) := by
      filter_upwards [hw,hf,hg] with n hn hm hk
      exact ⟨hn,hm,hk⟩
    refine (hK.image hc).tendsto_nhds_of_unique_mapClusterPt
      (hu.mono fun n hn => ⟨u n,hn,rfl⟩) fun y _ hy => ?_
    obtain ⟨φ,hφ,hyφ⟩ := hy.tendsto_subseq
    obtain ⟨⟨W,F,G⟩,⟨hW,hF,hG⟩,ψ,hψ,hp⟩ := hK.tendsto_subseq'
      (x:=u ∘ φ) (hφ.tendsto_atTop.eventually hu).frequently
    have he : y = J (W,F,G) :=
      tendsto_nhds_unique (hyφ.comp hψ.tendsto_atTop) ((hc.tendsto _).comp hp)
    exact he.trans (hlim (φ ∘ ψ) (hφ.comp hψ) _ hW _ hF _ hG hp.fst_nhds hp.snd_nhds.fst_nhds hp.snd_nhds.snd_nhds)

/-- A countable dense sequence of retained links suffices to calibrate
two compact families of conditional representatives. -/
theorem retained_dense_agreement
    (f g : ℕ → C(GaugeField (a*2),ℂ))
    (hf : ∀ᶠ n in atTop, f n ∈ retainedTests a D M)
    (hg : ∀ᶠ n in atTop, g n ∈ retainedTests a D M)
    (v : ℕ → GaugeField (a*2)) (hv : DenseRange v)
    (h : ∀ j, Tendsto (fun n => f n (v j) - g n (v j)) atTop (𝓝 0)) :
    Tendsto (fun n => f n - g n) atTop (𝓝 0) := by
  have ht := (retainedTests_compact a D M).2
  have hc := (ht.prod ht).image
    (show Continuous (fun p : C(GaugeField (a*2),ℂ) × C(GaugeField (a*2),ℂ) => p.1-p.2)
      from continuous_fst.sub continuous_snd)
  refine hc.tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [hf,hg] with n hn hm
    exact ⟨(f n,g n),⟨hn,hm⟩,rfl⟩
  intro F _ hF
  obtain ⟨φ,hφ,hcφ⟩ := hF.tendsto_subseq
  apply ContinuousMap.ext
  have he : (F : GaugeField (a*2) → ℂ) = (fun _ => 0) := by
    apply hv.equalizer F.continuous continuous_const
    funext j
    exact tendsto_nhds_unique (((continuous_eval_const (v j)).tendsto F).comp hcφ)
      ((h j).comp hφ.tendsto_atTop)
  exact fun u => congrFun he u

end
end Paper.Occupied
