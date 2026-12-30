import TwistedVacuum.Extension
import TwistedVacuum.Mixed

/-! The physical filled bra, onsite pair exponential, mass insertion and second quantization. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
variable {Q A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable {n : ℕ}

def occupation (i : Slot n) : Bool := decide (i.2.1.val < 2)

def quantize [Fintype Q] (F : Fermions Q A) (M : Matrix Q Q ℂ) : A :=
  ∑ i, ∑ j, M i j • (F.creation i * F.removal j)

def createPair (F : Fermions (Slot n) A) (x : Site n) (c : Fin 3) : A :=
  F.creation (x,2,c) * F.creation (x,3,c) - F.removal (x,0,c) * F.removal (x,1,c)

def massPair (F : Fermions (Slot n) A) (x : Site n) (c : Fin 3) : A :=
  F.creation (x,0,c) * F.creation (x,1,c) - F.removal (x,2,c) * F.removal (x,3,c)

def initial (F : Fermions (Slot n) A) : A := ∑ x, ∑ c, createPair F x c

def insertion (F : Fermions (Slot n) A) : A := ∑ x, ∑ c, massPair F x c

variable [NormedAlgebra ℝ A]

def heat (F : Fermions (Slot n) A) (H : Op n) (u m : ℝ) : A :=
  exponential (m • insertion F) * exponential (u • quantize F H) * exponential (initial F)

def functional (F : Fermions (Slot n) A) (H : Op n) (u m : ℝ) : ℝ :=
  (F.vacuum (heat F H u m)).re

def comparison [NeZero n] (F : Fermions (Slot n) A) (u m : ℝ) (S : Axes)
    (U : Config n) : ℝ := functional F (mixed S U) u m

#print axioms TwistedVacuum.occupation
#print axioms TwistedVacuum.quantize
#print axioms TwistedVacuum.createPair
#print axioms TwistedVacuum.massPair
#print axioms TwistedVacuum.initial
#print axioms TwistedVacuum.insertion
#print axioms TwistedVacuum.heat
#print axioms TwistedVacuum.functional
#print axioms TwistedVacuum.comparison

end TwistedVacuum
end
