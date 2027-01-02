import MeshOperator

/-! # The gauge restriction of the limiting Fock functional

Both limits along the same microscopic trajectory agree on all bounded
measurable scalar gauge operators. In particular the limiting Fock
functional sends the constant identity operator to one.
-/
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

theorem gauge_operator_integrable {n : Side}
    (f : GaugeField (n*2) → ℂ) (hf : Measurable f) {r : ℝ} (hr : ∀ u, ‖f u‖ ≤ r) :
    Integrable (fun u : Orbit n => f (readLinks u) • (1 : FC (Single n))) (city n) := by
  have hm := (hf.comp (read_links_preserve n).measurable).aestronglyMeasurable
    (μ := city n)
  refine Integrable.of_bound (hm.smul aestronglyMeasurable_const) (r * ‖(1 : FC (Single n))‖) ?_
  exact ae_of_all _ fun u => (norm_smul _ _).trans_le
    (mul_le_mul_of_nonneg_right (hr (readLinks u)) (norm_nonneg _))

variable (depth : ℕ → ℕ) (hd : Tendsto depth atTop atTop)
    (H : ∀ n, MeshPath J q m (depth n))
    (μ : ProbabilityMeasure (GaugeField (cell m B R.L i*2)))
    (ψ : integrableOperators (cell m B R.L i) →L[ℂ] ℂ)
    (hFock : ∀ (F : Orbit (cell m B R.L i) → FC (Single (cell m B R.L i)))
      (hF : Integrable F (city _)),
      Tendsto (fun n => retainedRatio ((H n).v i) F) atTop (𝓝 (ψ (hF.toL1 F))))
    (hGauge : ∀ f : GaugeField (cell m B R.L i*2) → ℂ, Measurable f →
      ∀ r : ℝ, (∀ u, ‖f u‖ ≤ r) →
      Tendsto (fun n => meshReading (H n) i f) atTop
        (𝓝 (∫ U, f U ∂(μ : Measure (GaugeField (cell m B R.L i*2))))))

include hd H hFock hGauge

theorem mesh_operator_agreement (f : GaugeField (cell m B R.L i*2) → ℂ)
    (hf : Measurable f) {r : ℝ} (hr : ∀ u, ‖f u‖ ≤ r) :
    ψ ((gauge_operator_integrable f hf hr).toL1
        (fun u => f (readLinks u) • (1 : FC (Single (cell m B R.L i))))) =
      ∫ U, f U ∂(μ : Measure (GaugeField (cell m B R.L i*2))) := by
  refine tendsto_nhds_unique (hFock _ (gauge_operator_integrable f hf hr))
    ((hGauge f hf r hr).congr' ?_)
  filter_upwards [hd.eventually (eventually_gt_atTop i)] with n hn
  exact (meshReading_eq (H n) hn f hf hr).trans
    (orbit_scalar_eq_retained ((H n).v i) (f ∘ readLinks))

theorem mesh_operator_unital :
    ψ (Lp.const 1 (city (cell m B R.L i)) (1 : FC (Single (cell m B R.L i)))) = 1 := by
  let f : GaugeField (cell m B R.L i*2) → ℂ := fun _ => 1
  have hr : ∀ u, ‖f u‖ ≤ 1 := fun _ => norm_one.le
  have he := mesh_operator_agreement depth hd H μ ψ hFock hGauge f measurable_const hr
  have h1 : (gauge_operator_integrable f measurable_const hr).toL1
      (fun u => f (readLinks u) • (1 : FC (Single (cell m B R.L i)))) =
      Lp.const 1 (city (cell m B R.L i)) (1 : FC (Single (cell m B R.L i))) := by
    apply Lp.ext
    refine (gauge_operator_integrable f measurable_const hr).coeFn_toL1.trans ?_
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_const _ _ _).symm
    exact ae_of_all _ fun u => one_smul ℂ (1 : FC (Single (cell m B R.L i)))
  rw [h1] at he
  simpa only [f,integral_const,probReal_univ,one_smul] using he

theorem mesh_operator_norm_lower : 1 ≤ ‖ψ‖ := by
  have h := ψ.le_opNorm (Lp.const 1 (city (cell m B R.L i)) (1 : FC (Single (cell m B R.L i))))
  rw [mesh_operator_unital depth hd H μ ψ hFock hGauge, norm_one,
    Lp.norm_const _ _ _ one_ne_zero,probReal_univ,Real.one_rpow,norm_one,one_mul,mul_one] at h
  exact h

end
end Paper.Occupied
