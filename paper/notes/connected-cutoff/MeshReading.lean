import OrbitBudget
import ForestVariation

/-! # Multiscale readings for the native mesh, with arbitrary wave and coupling sequence -/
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
    (J : Robes N V W) (q : Chi) (S : ∀ i, Loom (cell m B R.L i))
    {k : ℕ} (X : V.L.Last U W.C m k)

variable (hroof : ∀ i, Roof _ J.k J.roomX J.n (S i))
    (hsize : ∀ i, J.h ≤ (cell m B R.L i).val)
    (hpose : ∀ i, ∀ (F : Forest (ratio (apt m B R.L i)))
      (Z : Pane (cell m B R.L (i+1))) (s : Orbit (cell m B R.L i)),
      JointB (apt m B R.L i) (seine (apt m B R.L i) F q J.d Z (S i s),S i s) J.roomX)


variable (Q : ℕ → Op Slot) (β : ℕ → ℝ)
    (b : ℝ) (t : RG.BudgetPoint) (ht : t.threshold ≤ J.k) (hu : J.k ≤ J.roomX)
    (v : ∀ i, OrbitVector (cell m B R.L i))
    (h0 : ∀ u, v k u = bareVector U K.top.clip b t.threshold u.1)
    (hs : ∀ i < k, v i =ᵐ[city _] meshStep J q S X i (β i) (Q i) (v (i+1)))
    {i : ℕ} (hi : i ≤ k)

local notation "τ" => (fun j => meshStep J q S X j (β j) (Q j))
local notation "μ" => (mesh m R.L)
local notation "φ" => (fun j (_ : j < k) => meshStep_preserves J q S X hroof hsize hpose j (β j) (Q j))
local notation "ψ" => (fun j (_ : j < k) => meshStep_contracts J q S X hroof hsize hpose j (β j) (Q j))
local notation "γ" => (fun j (_ : j < k) => meshStep_congr J q S X j (β j) (Q j))
include hroof hsize hpose ht hu h0 hs hi
open scoped ComplexOrder

theorem mesh_positive :
    (∀ᵐ u ∂city _, 0 ≤ beamZ _ (v i u)) ∧
    orbitValue (v i) = (massPartition (opposite (cell m B R.L k))
      (sharpLaw (cell m B R.L k) K.top.clip b t.threshold) 0 : ℂ) ∧ orbitValue (v i) ≠ 0 :=
  ⟨orbit_partition_positive U μ τ K.top.clip b t k (hroof k) ht hu J.hr.le
      (J.gran.trans (hsize k)) φ ψ v γ h0 hs hi,
   orbit_partition_mass U μ τ K.top.clip b t k (hroof k) ht hu J.hr.le
      (J.gran.trans (hsize k)) φ v γ h0 hs hi,
   (orbit_partition U μ τ K.top.clip b t k (hroof k) ht hu J.hr.le
      (J.gran.trans (hsize k)) φ v γ h0 hs hi).1⟩

theorem mesh_expectation {O : GaugeField (Domain (μ k) B) → Grassmann (cell m B R.L k)}
    (hO : Tame O) :
    orbitValue (downMark U μ τ K.top.clip b t k i O) / orbitValue (v i) =
      expectation 0 (actionCutoff t.threshold b (flowAction K.top.clip)) O :=
  orbit_expectation U μ τ K.top.clip b t k (hroof k) ht hu J.hr.le
    (J.gran.trans (hsize k)) φ v γ h0 hs hi hO

theorem mesh_correlation (s : ℝ) (Z : Matrix Paper.Field Paper.Field ℂ) {n : ℕ}
    (l : Fin n → Paper.Field) (f : (Fin n → Space) → ℂ) :
    (∑ x : Fin n → Paper.Lattice (cell m B R.L k),
      (s:ℂ)^(4*n) * f (fun j => position s (x j)) *
      (orbitValue (downMark U μ τ K.top.clip b t k i (ConnectedCutoff.column x l Z)) / orbitValue (v i))) =
    latticeCorrelation (N:=cell m B R.L k) s 0
      (actionCutoff t.threshold b (flowAction K.top.clip)) Z l f :=
  orbit_correlation U μ τ K.top.clip b t k (hroof k) ht hu J.hr.le
    (J.gran.trans (hsize k)) φ v γ h0 hs hi s Z l f

theorem mesh_mass_ratio {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {n : ℕ}
    (x : Fin n → Paper.Lattice (cell m B R.L k)) (l : Fin n → Paper.Field)
    (Z : Matrix Paper.Field Paper.Field ℂ) :
    orbitNorm (downMark U μ τ K.top.clip b t k i (ConnectedCutoff.column x l Z)) / ‖orbitValue (v i)‖ ≤
      (∏ j, ∑ f, ‖Z (l j) f‖ * minorFieldFactor (Real.sqrt a)⁻¹ f) *
        (massPartition (opposite (cell m B R.L k)) (sharpLaw (cell m B R.L k) K.top.clip b t.threshold) a /
         massPartition (opposite (cell m B R.L k)) (sharpLaw (cell m B R.L k) K.top.clip b t.threshold) 0) :=
  orbit_mass_ratio U μ τ K.top.clip b t k (hroof k) ht hu J.hr.le
    (J.gran.trans (hsize k)) φ ψ v γ h0 hs hi ha ha1 x l Z

end
end Paper.Occupied
