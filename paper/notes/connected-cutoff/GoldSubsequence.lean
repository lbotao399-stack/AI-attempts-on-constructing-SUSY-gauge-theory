import GoldVacuum

/-! # Subsequential convergence with both vacuum and tests moving

The same subsequence gives uniform convergence of the normalized
vacuum and the marked gauge test. Their integral is the original
expectation. This does not assert uniqueness of subsequential limits.
-/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section
variable {a : Side} {D M : ℝ}

theorem retained_integral_continuous (n : Side) :
    Continuous (fun g : C(GaugeField (n*2),ℂ) => ∫ s, g (readLinks s) ∂city _) := by
  have hi (g : C(GaugeField (n*2),ℂ)) :
      Integrable (fun s => g (readLinks s)) (city _) :=
    Integrable.of_bound (g.measurable.comp (read_links_preserve n).measurable).aestronglyMeasurable
      ‖g‖ (ae_of_all _ fun s => g.norm_coe_le_norm _)
  refine LipschitzWith.continuous (K:=1) (lipschitzWith_iff_dist_le_mul.mpr fun f g => ?_)
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  rw [← integral_sub (hi f) (hi g)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := integral_mono ((hi f).sub (hi g)).norm (integrable_const ‖f-g‖)
    (fun s => (f-g).norm_coe_le_norm (readLinks s))
  simpa only [integral_const,probReal_univ,one_smul] using! h

theorem retained_moving_subsequence
    (z g : ℕ → C(GaugeField (a*2),ℂ))
    (hz : ∀ n, z n ∈ retainedVacua a D)
    (ht : ∀ n, (∫ s, z n (readLinks s) ∂city _) = 1)
    (hg : ∀ n, g n ∈ retainedTests a D M) :
    ∃ Z ∈ retainedVacua a D, (∫ s, Z (readLinks s) ∂city _) = 1 ∧
      ∃ F ∈ retainedTests a D M, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (z ∘ φ) atTop (𝓝 Z) ∧ Tendsto (g ∘ φ) atTop (𝓝 F) ∧
        Tendsto (fun n => ∫ s, z (φ n) (readLinks s) * g (φ n) (readLinks s) ∂city _)
          atTop (𝓝 (∫ s, Z (readLinks s) * F (readLinks s) ∂city _)) := by
  have hc := (retainedVacua_compact a D).2.prod (retainedTests_compact a D M).2
  obtain ⟨⟨Z,F⟩,⟨hZ,hF⟩,φ,hφ,hl⟩ := hc.tendsto_subseq
    (x:=fun n => (z n,g n)) (fun n => ⟨hz n,hg n⟩)
  have hv : Tendsto (z ∘ φ) atTop (𝓝 Z) := (continuous_fst.tendsto (Z,F)).comp hl
  have hf : Tendsto (g ∘ φ) atTop (𝓝 F) := (continuous_snd.tendsto (Z,F)).comp hl
  refine ⟨Z,hZ,?_,F,hF,φ,hφ,hv,hf,?_⟩
  · have hp := ((retained_integral_continuous a).tendsto Z).comp hv
    exact tendsto_nhds_unique hp (by simpa only [Function.comp_def,ht] using
      (tendsto_const_nhds (α:=ℕ) (x:=(1:ℂ)) (f:=atTop)))
  · exact ((retained_integral_continuous a).tendsto (Z*F)).comp (hv.mul hf)

theorem retained_value_subsequence (y : ℕ → ℂ)
    (h : ∀ n, ∃ Z ∈ retainedVacua a D, (∫ s, Z (readLinks s) ∂city _) = 1 ∧
      ∃ F ∈ retainedTests a D M, (∫ s, Z (readLinks s) * F (readLinks s) ∂city _) = y n) :
    ∃ Z ∈ retainedVacua a D, (∫ s, Z (readLinks s) ∂city _) = 1 ∧
      ∃ F ∈ retainedTests a D M, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (y ∘ φ) atTop (𝓝 (∫ s, Z (readLinks s) * F (readLinks s) ∂city _)) := by
  choose z hz ht hh using h
  choose g hg hy using hh
  obtain ⟨Z,hZ,h₁,F,hF,φ,hφ,_,_,he⟩ := retained_moving_subsequence z g hz ht hg
  exact ⟨Z,hZ,h₁,F,hF,φ,hφ,he.congr' (Eventually.of_forall fun n => hy (φ n))⟩

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (β : ℕ → ℝ) (i d : ℕ)
    (hD : |β (i+1)*K.bind.penalty| ≤ D) (hM : 0 ≤ M)
    {b : ℝ} {w : SU2 → ℝ} (h : ChiralEntry (cell m B R.L (i+(d+1))) b w)
include G hD hM h

theorem retainedBeam_represents
    {O : GaugeField (cell m B R.L (i+(d+1))*2) → Grassmann (cell m B R.L (i+(d+1)))}
    (ho : Tame O)
    (hI : (∫ u, ‖sourceBeam b w O u‖ ∂city _) ≤
      M * ‖∫ u, sourceBeam (N:=cell m B R.L (i+(d+1))) b w (fun _ => 1) u ∂city _‖) :
    ∃ Z ∈ retainedVacua (cell m B R.L i) D, (∫ s, Z (readLinks s) ∂city _) = 1 ∧
      ∃ F ∈ retainedTests (cell m B R.L i) D M,
        (∫ s, Z (readLinks s) * F (readLinks s) ∂city _) = expectation b w O := by
  let z := retainedBeam G m B β i (d+1) b w (fun _ => 1)
  let c := ∫ s, z s ∂city _
  obtain ⟨_,Z,hZ,hz,h₁⟩ := retainedBeam_vacuum G m B β i d hD h z (ae_eq_refl _)
  obtain ⟨F,hF,_,_,he⟩ := retainedBeam_compact_test G m B β i d hD hM h ho hI
  refine ⟨Z,hZ,h₁,F,hF,?_⟩
  rw [← he,← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [hz] with s hs
  change Z (readLinks s) * F (readLinks s) = z s * F (readLinks s) / c
  rw [hs,div_mul_eq_mul_div]

end
end Paper.Occupied
