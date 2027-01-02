import MeshPath
import ForestScalar
import OrbitGauge

/-! # The retained scalar observable as an actual sharp microscopic insertion -/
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

theorem retainedRatio_congr {s : Side} {v w : OrbitVector s} (h : v =ᵐ[city s] w)
    (F : Orbit s → FC (Single s)) : retainedRatio v F = retainedRatio w F := by
  unfold retainedRatio orbitValue
  congr 1
  · apply integral_congr_ae
    filter_upwards [h] with u hu
    rw [hu]
  · apply integral_congr_ae
    filter_upwards [h] with u hu
    rw [hu]

variable {J : Robes N V W} {q : Chi} {k i : ℕ} (H : MeshPath J q m k)
    (hi : i ≤ k) (f : BoundedContinuousFunction (GaugeField (cell m B R.L i*2)) ℂ)

def bareGaugeTest (x : GaugeField (cell m B R.L k*2)) :=
  meshPull V m B H.β hi (fun u => f (readLinks u))
    (portLinks x,Classical.arbitrary (Ids (cell m B R.L k)))

theorem bareGaugeTest_read (u : Orbit (cell m B R.L k)) :
    bareGaugeTest H hi f (readLinks u) =
      meshPull V m B H.β hi (fun s => f (readLinks s)) u := by
  unfold bareGaugeTest
  rcases hi.eq_or_lt with rfl | hi
  · rw [meshPull_self]
    rfl
  exact meshPull_gauge V m B H.β hi _ rfl

theorem bareGaugeTest_measurable : Measurable (bareGaugeTest H hi f) :=
  (meshPull_measurable V m B H.β hi _
    (f.continuous.measurable.comp (read_links_preserve _).measurable)).comp
    ((portLinks_preserve _).measurable.prodMk measurable_const)

theorem bareGaugeTest_le (x : GaugeField (cell m B R.L k*2)) :
    ‖bareGaugeTest H hi f x‖ ≤ ‖f‖ :=
  meshPull_le V m B H.β hi (fun u => f (readLinks u)) (fun _ => f.norm_coe_le_norm _)
    (portLinks x,Classical.arbitrary (Ids (cell m B R.L k)))

theorem bareGaugeTest_expectation :
    expectation 0 (actionCutoff H.t.threshold H.b (flowAction K.top.clip))
      (fun x => bareGaugeTest H hi f x • (1 : Grassmann (cell m B R.L k))) =
    gaugeReading (H.v i) f := by
  let g := fun u : Orbit (cell m B R.L i) => f (readLinks u)
  have hg : Measurable g := f.continuous.measurable.comp (read_links_preserve _).measurable
  have hb : ∀ u, ‖g u‖ ≤ ‖f‖ := fun _ => f.norm_coe_le_norm _
  have ho := orbitMark_envelope U K.top.clip H.b (H.roof k) H.regular H.room J.hr.le
    (J.gran.trans (H.size k)) (tame_const 1)
  have ha := downMark_agrees U (mesh m R.L)
    (fun j => meshStep J q H.S H.X j (H.β j) (H.Q j)) K.top.clip H.b H.t k
    H.v (fun j _ => meshStep_congr J q H.S H.X j (H.β j) (H.Q j)) H.bare H.recur hi
  rw [← initial_scalar_read U (mesh m R.L k) K.top.clip H.b (bareGaugeTest H hi f) H.t
    (H.roof k) H.regular H.room J.hr.le (J.gran.trans (H.size k))
    (bareGaugeTest_measurable H hi f) ⟨‖f‖,bareGaugeTest_le H hi f⟩]
  simp_rw [bareGaugeTest_read]
  exact (meshPull_retained J q H.S H.X H.roof H.size H.pose H.β H.Q hi _ ho g hg hb).trans
    ((retainedRatio_congr ha _).trans (orbit_scalar_eq_retained _ g).symm)

end
end Paper.Occupied
