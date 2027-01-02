import GoldMoving

/-! The normalized vacuum comparison only needs the countably many
fixed discrepancies at prior depths, tested against later discrepancies.
Uniform convergence then gives all fixed probes and every bounded
moving probe. -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section

variable {a : Side} {D : ℝ}

theorem retained_past_agreement {S : Set C(GaugeField (a*2),ℂ)} (hc : IsCompact S)
    (f : ℕ → C(GaugeField (a*2),ℂ)) (hf : ∀ᶠ n in atTop, f n ∈ S)
    (h : ∀ᶠ m in atTop, Tendsto
      (fun n => ∫ s, f n (readLinks s) * star (f m (readLinks s)) ∂city _) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  refine hc.tendsto_nhds_of_unique_mapClusterPt hf fun Z _ hZ => retained_separation Z ?_
  obtain ⟨φ,hφ,he⟩ := hZ.tendsto_subseq
  have hp := ((retained_integral_continuous a).tendsto (Z * star Z)).comp
    ((tendsto_const_nhds (x:=Z)).mul he.star)
  refine tendsto_nhds_unique hp (tendsto_const_nhds.congr' ?_)
  filter_upwards [hφ.tendsto_atTop.eventually h] with m hm
  have hl := ((retained_integral_continuous a).tendsto (Z * star (f (φ m)))).comp
    (he.mul (tendsto_const_nhds (x:=star (f (φ m)))))
  exact (tendsto_nhds_unique hl (hm.comp hφ.tendsto_atTop)).symm

theorem retained_past_tests
    (z w : ℕ → C(GaugeField (a*2),ℂ)) (hz : ∀ᶠ n in atTop, z n ∈ retainedVacua a D)
    (hw : ∀ᶠ n in atTop, w n ∈ retainedVacua a D)
    (h : ∀ᶠ m in atTop, Tendsto
      (fun n => ∫ s, (z n (readLinks s) - w n (readLinks s)) *
        star (z m (readLinks s) - w m (readLinks s)) ∂city _) atTop (𝓝 0)) :
    ∀ g : C(GaugeField (a*2),ℂ), Tendsto
      (fun n => ∫ s, (z n (readLinks s) - w n (readLinks s)) * g (readLinks s) ∂city _)
      atTop (𝓝 0) := by
  intro g
  have hc := (retainedVacua_compact a D).2
  have hf : Tendsto (fun n => z n - w n) atTop (𝓝 0) := by
    refine retained_past_agreement ((hc.prod hc).image
      (show Continuous (fun p : C(GaugeField (a*2),ℂ) × C(GaugeField (a*2),ℂ) => p.1-p.2)
       from continuous_fst.sub continuous_snd)) _ ?_ h
    filter_upwards [hz,hw] with n hn hm
    exact ⟨(z n,w n),⟨hn,hm⟩,rfl⟩
  have he := ((retained_integral_continuous a).tendsto (0*g)).comp
    (hf.mul (tendsto_const_nhds (x:=g)))
  simpa only [Function.comp_def,zero_mul,ContinuousMap.zero_apply,integral_zero,
    ContinuousMap.mul_apply,ContinuousMap.sub_apply] using he

theorem joint_past_tests
    {z z' y y' : ℕ → Orbit a → ℂ} {e e' : ℕ → ℂ}
    {H H' F F' : ℕ → C(GaugeField (a*2),ℂ)}
    (h : ∀ᶠ n in atTop, JointReading D (z n) (y n) (e n) (H n) (F n))
    (h' : ∀ᶠ n in atTop, JointReading D (z' n) (y' n) (e' n) (H' n) (F' n))
    (hp : ∀ᶠ m in atTop, Tendsto
      (fun n => ∫ s, (beamProbability (z n) s - beamProbability (z' n) s) *
       star (beamProbability (z m) s - beamProbability (z' m) s) ∂city _) atTop (𝓝 0)) :
    ∀ t : C(GaugeField (a*2),ℂ), Tendsto
      (fun n => ∫ s, (beamProbability (z n) s - beamProbability (z' n) s) * t (readLinks s) ∂city _)
        atTop (𝓝 0) := by
  intro t
  refine (retained_past_tests H H' (h.mono fun _ hn => hn.vacuum)
    (h'.mono fun _ hn => hn.vacuum) ?_ t).congr' ?_
  · filter_upwards [hp,h,h'] with m hm he he'
    refine hm.congr' ?_
    filter_upwards [h,h'] with n hn hn'
    simp only [he.normalized,he'.normalized,hn.normalized,hn'.normalized]
  · filter_upwards [h,h'] with n hn hn'
    simp only [hn.normalized,hn'.normalized]

end
end Paper.Occupied
