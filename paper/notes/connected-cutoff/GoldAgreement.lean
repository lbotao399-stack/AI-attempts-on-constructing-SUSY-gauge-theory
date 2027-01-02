import GoldSubsequence

/-! # Fixed continuous gauge tests determine uniform agreement on a compact family

In particular, weak agreement on a retained window upgrades to
uniform agreement of normalized vacuum densities. These hypotheses
refer to every fixed gauge test and do not impose a rate.
-/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section
variable {a : Side}

theorem retained_separation (Z : C(GaugeField (a*2),ℂ))
    (he : (∫ s, Z (readLinks s) * star (Z (readLinks s)) ∂city _) = 0) : Z = 0 := by
  let f := fun V => ‖Z V‖^2
  have hf : Continuous f := Z.continuous.norm.pow 2
  have hm := read_links_preserve a
  have h0 : (∫ V, f V ∂gaugeMeasure (a*2)) = 0 := by
    rw [← hm.map_eq,integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable,
      ← Complex.ofReal_eq_zero,← integral_complex_ofReal]
    simpa only [f,Complex.sq_norm,Complex.star_def,Complex.mul_conj] using he
  have ha : f =ᵐ[gaugeMeasure (a*2)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp h0
  have h := Measure.eq_of_ae_eq ha hf continuous_zero
  ext V
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero (show ‖Z V‖^2 = 0 from congrFun h V))

theorem retained_weak_zero {S : Set C(GaugeField (a*2),ℂ)} (hc : IsCompact S)
    (f : ℕ → C(GaugeField (a*2),ℂ)) (hf : ∀ᶠ n in atTop, f n ∈ S)
    (h : ∀ g : C(GaugeField (a*2),ℂ), Tendsto
      (fun n => ∫ s, f n (readLinks s) * g (readLinks s) ∂city _) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  refine hc.tendsto_nhds_of_unique_mapClusterPt hf fun Z _ hZ => retained_separation Z ?_
  obtain ⟨φ,hφ,he⟩ := hZ.tendsto_subseq
  have hl := ((retained_integral_continuous a).tendsto (Z * star Z)).comp
    (he.mul (tendsto_const_nhds (x:=star Z)))
  exact tendsto_nhds_unique hl ((h (star Z)).comp hφ.tendsto_atTop)

theorem retained_compact_agreement {S : Set C(GaugeField (a*2),ℂ)} (hc : IsCompact S)
    (z w : ℕ → C(GaugeField (a*2),ℂ)) (hz : ∀ᶠ n in atTop, z n ∈ S)
    (hw : ∀ᶠ n in atTop, w n ∈ S)
    (h : ∀ g : C(GaugeField (a*2),ℂ), Tendsto
      (fun n => ∫ s, (z n (readLinks s) - w n (readLinks s)) * g (readLinks s) ∂city _)
      atTop (𝓝 0)) :
    Tendsto (fun n => z n - w n) atTop (𝓝 0) := by
  refine retained_weak_zero ((hc.prod hc).image
    (show Continuous (fun p : C(GaugeField (a*2),ℂ) × C(GaugeField (a*2),ℂ) => p.1-p.2)
      from continuous_fst.sub continuous_snd)) _ ?_ h
  filter_upwards [hz,hw] with n hn hm
  exact ⟨(z n,w n),⟨hn,hm⟩,rfl⟩

theorem retained_vacuum_agreement {D : ℝ}
    (z w : ℕ → C(GaugeField (a*2),ℂ)) (hz : ∀ᶠ n in atTop, z n ∈ retainedVacua a D)
    (hw : ∀ᶠ n in atTop, w n ∈ retainedVacua a D)
    (h : ∀ g : C(GaugeField (a*2),ℂ), Tendsto
      (fun n => ∫ s, (z n (readLinks s) - w n (readLinks s)) * g (readLinks s) ∂city _)
      atTop (𝓝 0)) :
    Tendsto (fun n => z n - w n) atTop (𝓝 0) :=
  retained_compact_agreement (retainedVacua_compact a D).2 z w hz hw h

theorem retained_vacuum_moving {D : ℝ}
    (z w : ℕ → C(GaugeField (a*2),ℂ)) (hz : ∀ᶠ n in atTop, z n ∈ retainedVacua a D)
    (hw : ∀ᶠ n in atTop, w n ∈ retainedVacua a D)
    (h : ∀ g : C(GaugeField (a*2),ℂ), Tendsto
      (fun n => ∫ s, (z n (readLinks s) - w n (readLinks s)) * g (readLinks s) ∂city _)
      atTop (𝓝 0))
    (g : ℕ → C(GaugeField (a*2),ℂ)) {C : ℝ} (hg : ∀ᶠ n in atTop, ‖g n‖ ≤ C) :
    Tendsto (fun n => ∫ s, (z n (readLinks s) - w n (readLinks s)) * g n (readLinks s) ∂city _)
      atTop (𝓝 0) := by
  have hl := retained_vacuum_agreement z w hz hw h
  have ht : Tendsto (fun n => (z n-w n)*g n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun n => ‖z n-w n‖ * C) atTop (𝓝 0) from ?_)
    · filter_upwards [hg] with n hn
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
    · simpa only [norm_zero,zero_mul] using hl.norm.mul_const C
  have he := ((retained_integral_continuous a).tendsto 0).comp ht
  simpa only [Function.comp_def,ContinuousMap.zero_apply,integral_zero,
    ContinuousMap.mul_apply,ContinuousMap.sub_apply] using he

end
end Paper.Occupied
