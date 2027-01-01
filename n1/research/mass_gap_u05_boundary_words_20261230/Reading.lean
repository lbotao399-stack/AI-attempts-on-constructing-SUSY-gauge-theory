import BoundaryWords.Absorb
import PairedWords.MicroscopicGrid
import ThermalWords.Corrected

/-! Extract the two half factors from any reflected insertion. The first scalar is conjugated. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
variable {m : ℝ}


def joined (a : Fin 4) (P Q : Config n → Obs n) (U : Config n) :=
  linkStar a (P (mirror a U)) * Q U

def pairFactor (a : Fin 4) (u : ℝ) (d : ℕ) (U : Config n) :=
  halfFactor a u d (mirror a U) * halfFactor a u d U

theorem joined_absorb (a : Fin 4) (u : ℝ) (d : ℕ) (P Q : Config n → Obs n) (U : Config n) :
    joined a (absorb a u d P) (absorb a u d Q) U =
      (pairFactor a u d U:ℂ) • joined a P Q U := by
  rw [joined,joined,absorb,absorb,map_smulₛₗ,Complex.conj_ofReal,smul_mul_assoc,
    mul_smul_comm,smul_smul,pairFactor,Complex.ofReal_mul]

def readAt (b : Bool) (P : Obs n) (U : Config n) (u m : ℝ) :=
  prepared (readObs (bitFermions occupation) b P) (wilsonH U) u m

theorem read_scale (b : Bool) (P : Obs n) (U : Config n) (u m : ℝ) (z : ℂ) :
    readAt b (z • P) U u m = readAt b P U u m * z := by
  rw [readAt,readAt,map_smul,prepared_eq,prepared_eq,smul_mul_assoc,map_smul,smul_eq_mul,mul_comm]

theorem pair_read (b : Bool) (a : Fin 4) (u m : ℝ) (d : ℕ) (P Q : Config n → Obs n) (U : Config n) :
    readAt b (joined a (absorb a u d P) (absorb a u d Q) U) U u m =
      readAt b (joined a P Q U) U u m * (pairFactor a u d U:ℂ) := by
  rw [joined_absorb,read_scale]

#print axioms BoundaryWords.joined
#print axioms BoundaryWords.pairFactor
#print axioms BoundaryWords.joined_absorb
#print axioms BoundaryWords.readAt
#print axioms BoundaryWords.read_scale
#print axioms BoundaryWords.pair_read

end BoundaryWords
end
