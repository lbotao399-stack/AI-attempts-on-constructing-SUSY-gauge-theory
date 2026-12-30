import Recovered.Route
import Recovered.Table

/-! One tower with fields entering the roots and both ends at the same time. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Config Op SU2)
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix)
open XuGap.ActualMagneticSignedPaths (Step)
variable {n k : ℕ} [NeZero n] {a : ℝ} {A : Config n}
variable {d : Caps}
structure Motion (d : Caps) (n : ℕ) [NeZero n] (a : ℝ) where
  depth : ℕ
  tower : Tower depth d
  one : Dressed (tower.f.term depth) n
  two : Dressed (tower.g.term depth) n
  scalar : Scalar (tower.s.term depth) n
  positive : 0 < a
  r1 : a ≤ tower.f.a depth
  r2 : a ≤ tower.g.a depth
  r3 : a ≤ tower.s.a depth
  path1 : joined one
  path2 : joined two
  conj : scalar.paired

variable (Z : Motion d n a)

def Motion.graphs (A : Config n) : Couple Z.tower n :=
  ⟨Z.one.transport A,Z.two.transport A⟩

theorem Motion.support (A : Config n) : Support (Z.graphs A) a :=
  ⟨Z.positive,Z.r1,Z.r2,Z.r3,joined_span Z.path1 A,joined_span Z.path2 A,
    Z.one.lengths,Z.two.lengths⟩

def Motion.table (A : Config n) : Table d n a :=
  from_labels (Z.support A) ⟨labels_transport Z.one A,labels_transport Z.two A⟩ Z.conj

def Motion.value (A : Config n) : Op n := (Z.table A).rows.read A

theorem Motion.identity (A : Config n) :
    Z.value A = (Z.one.transport A).read A + (Z.two.transport A).read A ∧
    (Z.table A).action.action A = Z.scalar.action A := ⟨rfl,rfl⟩

#print axioms XuGap.MagneticGrid.Recovered.Motion
#print axioms XuGap.MagneticGrid.Recovered.Motion.graphs
#print axioms XuGap.MagneticGrid.Recovered.Motion.support
#print axioms XuGap.MagneticGrid.Recovered.Motion.table
#print axioms XuGap.MagneticGrid.Recovered.Motion.value
#print axioms XuGap.MagneticGrid.Recovered.Motion.identity

end XuGap.MagneticGrid.Recovered
end
