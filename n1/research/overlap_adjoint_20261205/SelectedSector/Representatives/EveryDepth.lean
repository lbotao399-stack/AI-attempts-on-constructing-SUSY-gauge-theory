import SelectedSector.FittedTrajectory
import SelectedSector.StationaryPrefix
import SelectedSector.AnchoredFamily
import LatticeDag.Split.Lattice

/-! Before selecting any cutoffs, keep the original depth N at every
N. The input is a fitted history and signed stationary measurements at
each depth. There is no input trajectory, running slope or selected
sequence. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Energy LatticeDag.BoundsSplit

open ActualFiniteSU2OverlapU01 ActualU03TrajectoryPacket948


def Plateaus.fullMesh (P : Plateaus) (p N : ℕ) : Mesh :=
  { P.cut p 0 0 N with oldDepth := N }

theorem Plateaus.full_eq (P : Plateaus) (p : ℕ) (h : P.k p = 1) (N : ℕ) :
    P.fullMesh p N = P.cut p 0 0 N := by
  simp [fullMesh,cut,h]

structure EveryDepth where
  P : Plateaus
  p : ℕ
  step : P.k p = 1
  j : ℕ
  l : ℕ
  pos : 0 < l
  reference : P.n₀ = 32 * 3^j
  scale : P.L₁ = 3^l
  x : ℝ
  κ : ℝ
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  fit : ℕ → ∀ N, Tuning N x lo κ
  room : ∀ i N, ∀ δ ∈ Icc lo hi, |δ| ≤ (fit i N).packet.r 0/8
  Cg : ℝ
  Cf : ℝ
  E : ℝ
  read : ∀ i N, StationaryRead (P.fullMesh p N) i (fit i N) Cg Cf E

variable (B : EveryDepth)

def EveryDepth.schedule : Schedule atTop (fun _ : ℕ => (atTop : Filter ℕ)) where
  index := id
  large := tendsto_id
  mesh := B.P.fullMesh B.p
  constant _ _ := ⟨rfl,rfl⟩
  common _ _ := rfl
  depth _ := tendsto_id
  onset _ := by
    simpa only [Function.comp_def,Plateaus.fullMesh,Plateaus.cut,zero_add] using
      (tendsto_rpow_atTop (B.P.lower B.p)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  x := B.x
  δ := B.lo
  κ := B.κ
  fit := B.fit

theorem EveryDepth.signed (i : ℕ) : B.schedule.readings i :=
  ⟨B.Cg,B.Cf,B.E,Eventually.of_forall fun N => ⟨B.read i N⟩⟩

theorem EveryDepth.decay (r : ℕ) :
    Tendsto (fun N => (B.schedule.mesh N).logCost r) atTop (𝓝 0) := by
  apply (B.P.decay B.p 0 0 r).congr'
  exact Eventually.of_forall fun N => congrArg (fun M : Mesh => M.logCost r)
    (B.P.full_eq B.p B.step N).symm

def EveryDepth.trajectory : Trajectory := B.schedule.trajectory B.signed B.decay

def EveryDepth.interval : FitInterval B.trajectory where
  lo := B.lo
  hi := B.hi
  lt := B.lt
  pack i N := (B.fit i N).packet
  κ := B.κ
  room := B.room
  anchor i N := (B.fit i N).reading
  centered i N := (B.fit i N).centered
  realCorrection i N := (B.fit i N).realCorrection

theorem EveryDepth.lattices : Lattices B.interval.family B.j B.l where
  pos := B.pos
  spacing N := by
    change (B.P.fullMesh B.p N).spacing = _
    simp only [Mesh.spacing,Mesh.steps,Plateaus.fullMesh,Plateaus.cut,B.reference,B.scale,
      pow_mul,one_div,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  side _ := rfl

#print axioms XuGap.SelectedSector.Plateaus.fullMesh
#print axioms XuGap.SelectedSector.Plateaus.full_eq
#print axioms XuGap.SelectedSector.EveryDepth
#print axioms XuGap.SelectedSector.EveryDepth.schedule
#print axioms XuGap.SelectedSector.EveryDepth.signed
#print axioms XuGap.SelectedSector.EveryDepth.decay
#print axioms XuGap.SelectedSector.EveryDepth.trajectory
#print axioms XuGap.SelectedSector.EveryDepth.interval
#print axioms XuGap.SelectedSector.EveryDepth.lattices
end XuGap.SelectedSector
