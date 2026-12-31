import ActualCompleteOccupiedWickRepairRead
import OriginalActualThreeListArgumentMatrices948
import XuGap.ActualStationaryRectangularGraphRegister948
import XuGap.ActualStationaryRectangularWave948

/-! Bind the actual observed Integrand data to the ONE original
compatible rectangular inverse, and the raw/inherited/comparison
three-list arguments to the literal old physical spin matrices.
P1 is independently repaired/raw inherited reference; P0 is
compatible reference in the compressed inverse. They are not
identified off cap or after a hybrid. The actual scalar lambda
still comes from the same paired determinant branch, and actual
E_H coordinate read remains the supplied original evaluation. -/
noncomputable section
namespace XuGap.ActualCompleteOccupiedRectangularObservation
open scoped BigOperators Matrix
open Matrix CliffordAlgebra
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualCompleteOccupiedWickRepairRead
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualStationaryRectangularRows948
open XuGap.ActualStationaryRectangularEnds948

def OutputExcitations (m:ℕ) := (Slot m→ℂ)×(Slot m→ℂ)

local notation "Q0" m => (0:QuadraticForm ℂ (OutputExcitations m))

def particleBasis {m:ℕ}(i:Slot m):OutputExcitations m:=
  (Pi.single i 1,0)

def holeBasis {m:ℕ}(i:Slot m):OutputExcitations m:=
  (0,Pi.single i 1)

/-- The actual formal p_i h_j quadratic of Integrand (1), before
E_H evaluates projected output excitations. -/
def graphQuadratic {m:ℕ}(G:Op m):CliffordAlgebra (Q0 m):=
  ∑ i:Slot m,∑ j:Slot m,G i j •
    (ι (Q0 m) (particleBasis i)*ι (Q0 m) (holeBasis j))

/-- Literal finite exterior exponential of that quadratic: degrees
above twice card(Slot m) vanish in the zero-quadratic exterior
algebra. The source below uses this polynomial, not a graph
chosen independently of the rectangular inverse. -/
def graphPolynomial {m:ℕ}(G:Op m):CliffordAlgebra (Q0 m):=
  ∑ k ∈ Finset.range (Fintype.card (Slot m)+1),
    ((k.factorial:ℂ)⁻¹) • (graphQuadratic G)^k

def physicalOpen {n m:ℕ}
    (Ep:Matrix (Slot m) (Slot n) ℂ)
    (Eh:Matrix (Slot n) (Slot m) ℂ)
    (X:Matrix (Slot n) (ActualSlots (Slot n)) ℂ)
    (Y:Matrix (ActualSlots (Slot n)) (Slot n) ℂ)
    (i:ActualSlots (Slot n)):OutputExcitations m:=
  (fun a=>(Ep*X) a i,fun a=>(Y*Eh) i a)

/-- Common formula AFTER obtaining the two rows of the actual
same compressed inverse. Real chart obtains them by compressedRows;
the analytic trial uses the relative inverse from the real base. -/
def actualObservationFromRows {n m:ℕ}{J:Type*}[Fintype J][DecidableEq J]
    (AF:Matrix J (Slot n) ℂ)(AG:Matrix J (Slot m) ℂ)
    (P1 Cprev:Op n)(H Ccur:Op m)
    (K:Matrix (Slot n) J ℂ)(T:Matrix (Slot m) J ℂ)
    (outRead:CliffordAlgebra (Q0 m)→ₗ[ℂ]ℂ)
    (Iout Iin logLambda inputScalar gaugeAction inputCoefficient:ℂ):
    OccupiedObservation (f:=Slot n)(s:=ActualSlots (Slot n))(W:=OutputExcitations m):=
  let B:=1+Cprev
  let X:=actualCreation ((1/2:ℂ) • (1+chir)) (liftSpin spinJ) P1
  let Y:=actualRemoval ((1/2:ℂ) • (1-chir)) P1
  { M:=internal AF B K
    Xcols:=X
    Yrows:=Y
    opn:=physicalOpen (particleEnd T AF) (holeEnd B K AG H) X Y
    graphExp:=graphPolynomial (outputGraph T AG H-Ccur)
    outRead:=outRead
    Iout:=Iout
    Iin:=Iin
    logLambda:=logLambda
    inputScalar:=inputScalar
    gaugeAction:=gaugeAction
    inputCoefficient:=inputCoefficient }

/-- Actual REAL compatible rectangular observation, with Q the
actual left Gram inverse and P0 the compatible reference. -/
def actualRectangularObservation {n m:ℕ}{J:Type*}[Fintype J][DecidableEq J]
    (AF:Matrix J (Slot n) ℂ)(AG:Matrix J (Slot m) ℂ)
    (P1 P0 Cprev:Op n)(H Ccur:Op m)(Q:Matrix J J ℂ)
    (outRead:CliffordAlgebra (Q0 m)→ₗ[ℂ]ℂ)
    (Iout Iin logLambda inputScalar gaugeAction inputCoefficient:ℂ):
    OccupiedObservation (f:=Slot n)(s:=ActualSlots (Slot n))(W:=OutputExcitations m):=
  let L:=compressedRows AF (1+Cprev) AG P0 H Q
  actualObservationFromRows AF AG P1 Cprev H Ccur L.toRows₁ L.toRows₂
    outRead Iout Iin logLambda inputScalar gaugeAction inputCoefficient

/-- Actual analytic continuation: base columns and Q are fixed REAL
compatible chart. The trial uses the literal analytic AF,AG and
W=(1+deltaA L0)^-1 from the same relative inverse. Never form an
adjoint of a wave-scaled column to recompute compressedRows. The
conditions identifying W and logLambda are supplied by the native
actual_wave_inverse and original determinant series. -/
def actualRelativeRectangularObservation {n m:ℕ}{J:Type*}[Fintype J][DecidableEq J]
    (AF0 AF:Matrix J (Slot n) ℂ)(AG0 AG:Matrix J (Slot m) ℂ)
    (P1 P0 Cprev0 Cprev:Op n)(H Ccur:Op m)(Q W:Matrix J J ℂ)
    (outRead:CliffordAlgebra (Q0 m)→ₗ[ℂ]ℂ)
    (Iout Iin logLambda inputScalar gaugeAction inputCoefficient:ℂ):
    OccupiedObservation (f:=Slot n)(s:=ActualSlots (Slot n))(W:=OutputExcitations m):=
  let L:=compressedRows AF0 (1+Cprev0) AG0 P0 H Q * W
  actualObservationFromRows AF AG P1 Cprev H Ccur L.toRows₁ L.toRows₂
    outRead Iout Iin logLambda inputScalar gaugeAction inputCoefficient

end XuGap.ActualCompleteOccupiedRectangularObservation
end
#print axioms XuGap.ActualCompleteOccupiedRectangularObservation.actualRectangularObservation
