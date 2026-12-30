import TwistedVacuum.Klein

/-! A representation by complex-linear maps on the matrix of two occupation strings. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

abbrev Carrier (Q : Type) := Mat (State Q)
abbrev Super (Q : Type) [Fintype Q] [DecidableEq Q] := Carrier Q →L[ℂ] Carrier Q

def first (p : Bool) (i : Q) : Super Q :=
  LinearMap.toContinuousLinearMap {
    toFun X := (-Complex.I) • (klein Q * act p i * X)
    map_add' _ _ := by simp only [mul_add,smul_add]
    map_smul' z X := by rw [mul_smul_comm,smul_comm]; rfl
  }

def holePhase (p : Bool) : ℂ := if p then -Complex.I else Complex.I

def secondSide (p : Bool) (i : Q) : Super Q :=
  LinearMap.toContinuousLinearMap {
    toFun X := holePhase p • (klein Q * X * act p i)
    map_add' _ _ := by simp only [mul_add,add_mul,smul_add]
    map_smul' z X := by rw [mul_smul_comm,smul_mul_assoc,smul_comm]; rfl
  }

theorem first_apply (p : Bool) (i : Q) (X : Carrier Q) :
    first p i X = (-Complex.I) • (klein Q * act p i * X) := rfl

theorem second_apply (p : Bool) (i : Q) (X : Carrier Q) :
    secondSide p i X = holePhase p • (klein Q * X * act p i) := rfl

def sideAct (p : Bool) (i : Bool × Q) : Super Q :=
  if i.1 then secondSide p i.2 else first p i.2

def splitOcc (r : State Q) (i : Bool × Q) : Bool := if i.1 then !(r i.2) else r i.2

def projectorAt (r : State Q) : Carrier Q := fun s t => if s = r then (if t = r then 1 else 0) else 0

def evaluateAt (r : State Q) : Super Q →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun T := T (projectorAt r) r r
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

def twoSides (r : State Q) : Fermions (Bool × Q) (Super Q) where
  creation := sideAct true
  removal := sideAct false
  vacuum := evaluateAt r

#print axioms TwistedVacuum.Carrier
#print axioms TwistedVacuum.Super
#print axioms TwistedVacuum.first
#print axioms TwistedVacuum.holePhase
#print axioms TwistedVacuum.secondSide
#print axioms TwistedVacuum.first_apply
#print axioms TwistedVacuum.second_apply
#print axioms TwistedVacuum.sideAct
#print axioms TwistedVacuum.splitOcc
#print axioms TwistedVacuum.projectorAt
#print axioms TwistedVacuum.evaluateAt
#print axioms TwistedVacuum.twoSides

end TwistedVacuum
end
