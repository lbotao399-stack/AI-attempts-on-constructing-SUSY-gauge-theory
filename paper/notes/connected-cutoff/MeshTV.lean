import MeshCommon
import NoiseProbe
import NoiseReading
import NoiseCompact
import UniformProbe

/-! # Convergence uniform on bounded measurable tests of Haar L¹ norm at most one -/
set_option synthInstance.maxSize 24000
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.Tree MeasureTheory Filter ConnectedCutoff
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.Push.SectorMeasure
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder
open YM.CF.Vale YM.CF.Vale.Grace
variable {K : Pressure.Teller SU.group} {R : RG.Patch} {L : Precision.ChartRatio SU.group}
    {V : Grace K R L} {δ : ℝ} {m N B : Side} {U : Grasp V.U B δ} {W : GivenX V U}
open scoped Topology ComplexOrder

variable {J : Robes N V W} {q : Chi} {k i : ℕ}
theorem mesh_reading_oscillation (H : MeshPath J q m k) (hi : i < k)
    {f g : GaugeField (cell m B R.L i*2) → ℂ} (hf : Measurable f) (hg : Measurable g)
    {a b : ℝ} (hf1 : ∀ u, ‖f u‖ ≤ a) (hg1 : ∀ u, ‖g u‖ ≤ b) (r : ℝ)
    (h : ∀ Q : Pane (cell m B R.L i), ∃ x : C(Pane (cell m B R.L i), ℝ),
      (∀ V', x V' = (V.L.op (k-1-i) (kint m B R.L i)).noise (H.β i) Q V') ∧
      dist (noiseProbe f x) (noiseProbe g x) ≤ r) :
    dist (meshReading H i f) (meshReading H i g) ≤ r := by
  let T := V.L.op (k-1-i) (kint m B R.L i)
  have hm : Measurable (fun u => f u - g u) := hf.sub hg
  have hb : ∀ u, ‖f u - g u‖ ≤ a + b :=
    fun u => (norm_sub_le _ _).trans (add_le_add (hf1 u) (hg1 u))
  have ht := meshKernel V m B k i (H.β i)
  rw [meshReading_eq H hi f hf hf1,meshReading_eq H hi g hg hg1,dist_eq_norm,
    gaugeReading_sub (mesh_path_probability H hi.le).1 hf hg hf1 hg1,
    mesh_path_read H hi (fun u => f u - g u) hm hb]
  obtain ⟨hv,hp,_⟩ := mesh_path_probability H hi
  refine retained_scalar_le _ _ hv hp (scalarPull_measurable T (H.β i) _ ht
    (hm.comp (read_links_preserve _).measurable)) ?_
  refine scalarPull_noise_le T (H.β i) ht (fun u => f u - g u) hm hb ?_
  intro Q
  obtain ⟨x,hx,hr⟩ := h Q
  rw [dist_eq_norm,← noiseProbe_sub hf hg hf1 hg1 x] at hr
  unfold noiseProbe at hr
  simp_rw [hx] at hr
  exact hr

/-- No new subsequence. The supremum over tests comes *after* the depth is chosen. -/
theorem mesh_haar_L1_limit (depth : ℕ → ℕ) (hd : Tendsto depth atTop atTop)
    (H : ∀ n, MeshPath J q m (depth n)) {b : ℝ}
    (hb : ∀ᶠ n in atTop, |(H n).β i * K.bind.penalty| ≤ b)
    (μ : Measure (GaugeField (cell m B R.L i*2)))
    (hw : ∀ f : GaugeField (cell m B R.L i*2) → ℂ, Measurable f →
      ∀ r : ℝ, (∀ u, ‖f u‖ ≤ r) →
        Tendsto (fun n => meshReading (H n) i f) atTop (𝓝 (∫ U, f U ∂μ)))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ f : GaugeField (cell m B R.L i*2) → ℂ, Measurable f →
      (∃ r : ℝ, ∀ u, ‖f u‖ ≤ r) →
      (∫ u, ‖f u‖ ∂gaugeMeasure (cell m B R.L i*2)) ≤ 1 → dist (meshReading (H n) i f) (∫ U, f U ∂μ) < ε := by
  obtain ⟨D,hD,hdens⟩ := noise_compact (More (cell m B R.L i)) b
  let A := {f : GaugeField (cell m B R.L i*2) → ℂ | Measurable f ∧
    (∃ r : ℝ, ∀ u, ‖f u‖ ≤ r) ∧ (∫ u, ‖f u‖ ∂gaugeMeasure (cell m B R.L i*2)) ≤ 1}
  have ha : ∀ᶠ n in atTop, ∀ f ∈ A, ∀ g ∈ A, ∀ r : ℝ,
      (∀ x ∈ D, dist (noiseProbe f x) (noiseProbe g x) ≤ r) →
      dist (meshReading (H n) i f) (meshReading (H n) i g) ≤ r := by
    filter_upwards [hd.eventually (eventually_gt_atTop i),hb] with n hn hbn
    intro f hf g hg r hr
    refine mesh_reading_oscillation (H n) hn hf.1 hg.1 hf.2.1.choose_spec hg.2.1.choose_spec r fun Q => ?_
    obtain ⟨x,hx,hQ⟩ := hdens (V.L.op (depth n-1-i) (kint m B R.L i)) ((H n).β i) Q hbn
    exact ⟨x,hQ,hr x hx⟩
  have hu := uniform_probe_limit hD A noiseProbe
    (fun _ hf => noiseProbe_dist_le hf.1 hf.2.1.choose_spec hf.2.2) (fun f _ => noiseProbe_zero f)
    (fun n => meshReading (H n) i) (fun f => ∫ U, f U ∂μ)
    ha (fun f hf => hw f hf.1 _ hf.2.1.choose_spec) he
  exact hu.mono fun _ hn f hf hb hf1 => hn f ⟨hf,hb,hf1⟩

end
end Paper.Occupied
