import ActualMidpointSignedBasis
import ActualPhysicalEvenEndpair432

/-! Literal target relative initial and signed mass pair coefficients.
Author C01=+1,C23=−1, J=−CΓ has J01=J23=−1.
Initial is relative to filled Ω+, not bare creation over empty. -/
namespace Paper.ActualMidpointPairEndcaps
open Matrix TwistedVacuum
open Paper.ActualWilsonHeatRows Paper.ActualMidpointAssembleCross
open Paper.ActualPackedColorChannels Paper.ActualMidpointSignedBasis
noncomputable section
variable {N : ℕ+}

abbrev PairSiteIndex (P : ℕ) := Bool × HalfSite (N:=N) P × Fin 3

def pairFirst (P : ℕ) (k : PairSiteIndex (N:=N) P) : HalfRow (N:=N) P :=
  (k.2.1,(if k.1 then 2 else 0,k.2.2))
def pairSecond (P : ℕ) (k : PairSiteIndex (N:=N) P) : HalfRow (N:=N) P :=
  (k.2.1,(if k.1 then 3 else 1,k.2.2))

def initialSign (P : ℕ) (k : PairSiteIndex (N:=N) P) : ℝ :=
  if k.1 then -1 else 1
def massSign (P : ℕ) (k : PairSiteIndex (N:=N) P) : ℝ :=
  -initialSign P k

/-- Target Y_+ = a0 a1 − a2† a3†; its negative packed side
has coefficient minus and opposite letters. -/
def actualInitialGenerator (P : ℕ) : Super (HalfRow (N:=N) P) :=
  physicalPairSum (initialSign P) (fun k=>k.1) (pairFirst P) (pairSecond P)
def actualInitialLower (P : ℕ) : Carrier (HalfRow (N:=N) P) :=
  physicalLowerPairSum (initialSign P) (fun k=>k.1) (pairFirst P) (pairSecond P)

/-- Target B_+= −a0† a1† + a2 a3; negative side likewise
coefficient minus and opposite letters. -/
def actualMassGenerator (P : ℕ) : Super (HalfRow (N:=N) P) :=
  physicalPairSum (massSign P) (fun k=>!k.1) (pairFirst P) (pairSecond P)
def actualMassLower (P : ℕ) : Carrier (HalfRow (N:=N) P) :=
  physicalLowerPairSum (massSign P) (fun k=>!k.1) (pairFirst P) (pairSecond P)

theorem actual_initial_paired (P : ℕ) (X : Carrier (HalfRow (N:=N) P)) :
    actualInitialGenerator P X = actualInitialLower P*X+X*(actualInitialLower P)ᴴ :=
  physical_pair_sum_action (initialSign P) (fun k=>k.1) (pairFirst P) (pairSecond P) X

theorem actual_mass_paired (P : ℕ) (X : Carrier (HalfRow (N:=N) P)) :
    actualMassGenerator P X = actualMassLower P*X+X*(actualMassLower P)ᴴ :=
  physical_pair_sum_action (massSign P) (fun k=>!k.1) (pairFirst P) (pairSecond P) X

/-- Actual target constant pairing in the author spin frame. -/
def targetJ : Matrix (Fin 4) (Fin 4) ℂ := -chargeConj*gammaFive

theorem targetJ_entries :
    targetJ = !![0,-1,0,0;1,0,0,0;0,0,0,-1;0,0,1,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [targetJ,chargeConj,gammaFive,Matrix.mul_apply,Fin.sum_univ_four]

end
end Paper.ActualMidpointPairEndcaps
#print axioms Paper.ActualMidpointPairEndcaps.targetJ_entries
#print axioms Paper.ActualMidpointPairEndcaps.actual_initial_paired
#print axioms Paper.ActualMidpointPairEndcaps.actual_mass_paired
