import MeshReading
import OrbitRetained
import OrbitCompact

/-! # The native finite trajectory and common subsequence for retained gauge fields -/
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

/-- The data used from a finite orbit solution. No bounds on marks,
convergence, or nonvanishing assumptions enter this record. -/
structure MeshPath (J : Robes N V W) (q : Chi) (m : Side) (k : ℕ) where
  S : ∀ i, Loom (cell m B R.L i)
  X : V.L.Last U W.C m k
  Q : ℕ → Op Slot
  β : ℕ → ℝ
  b : ℝ
  t : RG.BudgetPoint
  v : ∀ i, OrbitVector (cell m B R.L i)
  roof : ∀ i, Roof _ J.k J.roomX J.n (S i)
  size : ∀ i, J.h ≤ (cell m B R.L i).val
  pose : ∀ i, ∀ (F : Forest (ratio (apt m B R.L i)))
      (Z : Pane (cell m B R.L (i+1))) (s : Orbit (cell m B R.L i)),
      JointB (apt m B R.L i) (seine (apt m B R.L i) F q J.d Z (S i s),S i s) J.roomX
  regular : t.threshold ≤ J.k
  room : J.k ≤ J.roomX
  bare : ∀ u, v k u = bareVector U K.top.clip b t.threshold u.1
  recur : ∀ i < k, v i =ᵐ[city _] meshStep J q S X i (β i) (Q i) (v (i+1))

variable {J : Robes N V W} {q : Chi} {k : ℕ}

theorem mesh_path_probability (H : MeshPath J q m k) {i : ℕ} (hi : i ≤ k) :
    Integrable (H.v i) (city _) ∧
      (∀ᵐ u ∂city _, 0 ≤ beamZ _ (H.v i u)) ∧ orbitValue (H.v i) ≠ 0 := by
  have hp := mesh_positive J q H.S H.X H.roof H.size H.pose H.Q H.β H.b H.t H.regular
    H.room H.v H.bare H.recur hi
  exact ⟨orbit_level_integrable U (mesh m R.L)
    (fun j => meshStep J q H.S H.X j (H.β j) (H.Q j)) K.top.clip H.b H.t k
    (H.roof k) H.regular H.room J.hr.le (J.gran.trans (H.size k))
    (fun j _ => meshStep_preserves J q H.S H.X H.roof H.size H.pose j (H.β j) (H.Q j))
    H.v (fun j _ => meshStep_congr J q H.S H.X j (H.β j) (H.Q j))
    H.bare H.recur hi, hp.1,hp.2.2⟩

/-- All periods, all retained levels, and every continuous gauge test
share a subsequence. The limit laws are on the physical doubled links. -/
theorem mesh_common_subsequence (period : ℕ → Side) (depth : ℕ → ℕ)
    (hd : Filter.Tendsto depth Filter.atTop Filter.atTop)
    (H : ∀ p n, MeshPath J q (period p) (depth n)) :
    ∃ (μ : ∀ p i, ProbabilityMeasure (GaugeField (cell (period p) B R.L i*2))) (φ : ℕ → ℕ),
      StrictMono φ ∧ ∀ p i (f : BoundedContinuousFunction (GaugeField (cell (period p) B R.L i*2)) ℂ),
      Filter.Tendsto (fun n => gaugeReading ((H p (φ n)).v i) f) Filter.atTop
        (𝓝 (∫ U, f U ∂(μ p i : Measure (GaugeField (cell (period p) B R.L i*2))))) := by
  obtain ⟨ν,φ,hφ,hν⟩ := orbit_gauge_subsequence
    (fun j : ℕ × ℕ => cell (period j.1) B R.L j.2)
    (fun j n => (H j.1 n).v j.2) (fun j =>
      (hd.eventually (Filter.eventually_ge_atTop j.2)).mono
        fun n hn => mesh_path_probability (H j.1 n) hn)
  exact ⟨fun p i => ν (p,i),φ,hφ,fun p i => hν (p,i)⟩

end
end Paper.Occupied
