import MeshBare

/-! # Common sharp ultraviolet limits for pulled gauge observables -/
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

def sharpGaugeReading (H : MeshPath J q m k)
    (f : BoundedContinuousFunction (GaugeField (cell m B R.L i*2)) ℂ) : ℂ :=
  if hi : i ≤ k then
    expectation 0 (actionCutoff H.t.threshold H.b (flowAction K.top.clip))
      (fun x => bareGaugeTest H hi f x • (1 : Grassmann (cell m B R.L k)))
  else 0

theorem sharpGaugeReading_bound (H : MeshPath J q m k)
    (f : BoundedContinuousFunction (GaugeField (cell m B R.L i*2)) ℂ) :
    ‖sharpGaugeReading H f‖ ≤ ‖f‖ := by
  unfold sharpGaugeReading
  split
  next hi =>
    rw [bareGaugeTest_expectation]
    obtain ⟨hv,hp,_⟩ := mesh_path_probability H hi
    exact orbit_scalar_le (H.v i) (fun u => f (readLinks u)) hv hp
      (f.continuous.measurable.comp (read_links_preserve _).measurable)
      (fun _ => f.norm_coe_le_norm _)
  next => rw [norm_zero]; exact norm_nonneg _

theorem sharpGaugeReading_limit (period : ℕ → Side) (depth : ℕ → ℕ)
    (hd : Tendsto depth atTop atTop)
    (H : ∀ p n, MeshPath J q (period p) (depth n)) :
    ∃ (μ : ∀ p i, ProbabilityMeasure (GaugeField (cell (period p) B R.L i*2))) (φ : ℕ → ℕ),
      StrictMono φ ∧ ∀ p i (f : BoundedContinuousFunction (GaugeField (cell (period p) B R.L i*2)) ℂ),
      Tendsto (fun n => sharpGaugeReading (H p (φ n)) f) atTop
        (𝓝 (∫ U, f U ∂(μ p i : Measure (GaugeField (cell (period p) B R.L i*2))))) := by
  obtain ⟨μ,φ,hφ,hm⟩ := mesh_common_subsequence period depth hd H
  refine ⟨μ,φ,hφ,fun p i f => (hm p i f).congr' ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually (hd.eventually (eventually_ge_atTop i))] with n hn
  rw [sharpGaugeReading,dif_pos hn,bareGaugeTest_expectation]

end
end Paper.Occupied
