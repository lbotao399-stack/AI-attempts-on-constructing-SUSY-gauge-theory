import JointSource
import MeshPath
import OrbitResidual

/-! # Projected error for a whole sharp correlation at a finite cutoff -/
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
variable {r : ℕ}

theorem mesh_threshold (H : MeshPath J q m k) :
    0 < H.t.threshold ∧ H.t.threshold ≤ 1/2000 :=
  ⟨H.t.threshold_pos,
    ((H.regular.trans H.room).trans J.hr.le).trans (by linarith only [U.baseY.2.1])⟩

def meshInsertion (H : MeshPath J q m k) (i : ℕ) (a : ℝ) (Z : Matrix Field Field ℂ)
    (l : Fin r → Field) (f : (Fin r → Space) → ℂ) : OrbitVector (cell m B R.L i) :=
  downMark U (mesh m R.L) (fun j => meshStep J q H.S H.X j (H.β j) (H.Q j))
    K.top.clip H.b H.t k i (jointSource a Z l f)

theorem mesh_joint_error (H : MeshPath J q m k) (hi : i ≤ k)
    (a : ℝ) (Z : Matrix Field Field ℂ) (l : Fin r → Field) (f : (Fin r → Space) → ℂ)
    {F : Orbit (cell m B R.L i) → FC (Single (cell m B R.L i))}
    (hF : Integrable F (city _)) :
    ‖latticeCorrelation (N:=cell m B R.L k) a 0
        (actionCutoff H.t.threshold H.b (flowAction K.top.clip)) Z l f -
        retainedRatio (H.v i) F‖ ≤
      orbitNorm (fun u => meshInsertion H i a Z l f u - acts (F u) (H.v i u)) /
        ‖orbitValue (H.v i)‖ := by
  rw [← jointSource_sharp a Z l f K.top.clip H.b (mesh_threshold H).1 (mesh_threshold H).2]
  exact orbit_expectation_retained_integrable U (mesh m R.L)
    (fun j => meshStep J q H.S H.X j (H.β j) (H.Q j)) K.top.clip H.b H.t k
    (H.roof k) H.regular H.room J.hr.le (J.gran.trans (H.size k))
    (fun j _ => meshStep_preserves J q H.S H.X H.roof H.size H.pose j (H.β j) (H.Q j))
    H.v (fun j _ => meshStep_congr J q H.S H.X j (H.β j) (H.Q j))
    H.bare H.recur hi (jointSource_tame a Z l f) hF

end
end Paper.Occupied
