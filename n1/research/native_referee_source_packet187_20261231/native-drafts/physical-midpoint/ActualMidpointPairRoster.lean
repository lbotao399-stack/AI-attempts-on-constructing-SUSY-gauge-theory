import ActualMidpointPairEndcaps
import ActualPhysicalPairPolynomial432

/-! Literal physical finite site/color pair roster, with two spin pairs
per site and every actual positive site exactly once. -/
namespace Paper.ActualMidpointPairRoster
open Matrix TwistedVacuum
open Paper.ActualMidpointAssembleCross Paper.ActualMidpointPairEndcaps
open Paper.ActualMidpointSignedBasis Paper.ActualMidReflection Paper.ActualMidpointCarrier
noncomputable section
variable {N : ℕ+}

def pairIndices (P : ℕ) : List (PairSiteIndex (N:=N) P) :=
  Finset.univ.toList

def initialRecords (P : ℕ) : List (PairRecord (HalfRow (N:=N) P)) :=
  (pairIndices P).map fun k => (initialSign P k,k.1,pairFirst P k,pairSecond P k)
def massRecords (P : ℕ) : List (PairRecord (HalfRow (N:=N) P)) :=
  (pairIndices P).map fun k => (massSign P k,!k.1,pairFirst P k,pairSecond P k)

def actualPackedY (P : ℕ) : OrderedPolynomial (Bool × HalfRow (N:=N) P) :=
  packedPairPolynomial (initialRecords P)
def actualPackedB (P : ℕ) : OrderedPolynomial (Bool × HalfRow (N:=N) P) :=
  packedPairPolynomial (massRecords P)

theorem actualPackedY_endcap (P : ℕ) (r : State (HalfRow (N:=N) P))
    (X : Carrier (HalfRow (N:=N) P)) :
    evaluatePolynomial (twoSides r) (actualPackedY P) X =
      packedPairLower (initialRecords P)*X+X*(packedPairLower (initialRecords P))ᴴ :=
  packed_pair_polynomial_action r (initialRecords P) X

theorem actualPackedB_endcap (P : ℕ) (r : State (HalfRow (N:=N) P))
    (X : Carrier (HalfRow (N:=N) P)) :
    evaluatePolynomial (twoSides r) (actualPackedB P) X =
      packedPairLower (massRecords P)*X+X*(packedPairLower (massRecords P))ᴴ :=
  packed_pair_polynomial_action r (massRecords P) X

/-- Literal actual physical source polynomial before basis packing.
Use the inverse signed permutation on the exact paired roster; every
same-chirality pair has product sign one. This gives actual old
Y=+a0 a1−a2†a3† and B=−a0†a1†+a2 a3 on each physical site/color,
as verified by the coordinate functions. -/
def actualPhysicalY (P : ℕ) (hP : 0<P) (hN : N.val=2*P) :
    OrderedPolynomial (Component N) :=
  pullPolynomial (signedPhysicalEquiv P hP hN).symm
    (physicalSign P ∘ (signedPhysicalEquiv P hP hN).symm) (actualPackedY P)

def actualPhysicalB (P : ℕ) (hP : 0<P) (hN : N.val=2*P) :
    OrderedPolynomial (Component N) :=
  pullPolynomial (signedPhysicalEquiv P hP hN).symm
    (physicalSign P ∘ (signedPhysicalEquiv P hP hN).symm) (actualPackedB P)

theorem actualY_pull (P : ℕ) (hP : 0<P) (hN : N.val=2*P) :
    pullPolynomial (signedPhysicalEquiv P hP hN) (physicalSign P)
      (actualPhysicalY P hP hN)=actualPackedY P :=
  pullPolynomial_inverse _ _ (physicalSign_sq P) _

theorem actualB_pull (P : ℕ) (hP : 0<P) (hN : N.val=2*P) :
    pullPolynomial (signedPhysicalEquiv P hP hN) (physicalSign P)
      (actualPhysicalB P hP hN)=actualPackedB P :=
  pullPolynomial_inverse _ _ (physicalSign_sq P) _

def initialRecord (P : ℕ) (k : PairSiteIndex (N:=N) P) :
    PairRecord (HalfRow (N:=N) P) :=
  (initialSign P k,k.1,pairFirst P k,pairSecond P k)
def massRecord (P : ℕ) (k : PairSiteIndex (N:=N) P) :
    PairRecord (HalfRow (N:=N) P) :=
  (massSign P k,!k.1,pairFirst P k,pairSecond P k)

def rawPair (c : ℂ) (b : Bool) (x : Lattice N) (i j : Fin 4) (a : Fin 3) :
    ℂ × List (Letter (Component N)) :=
  (c,[(b,(x,i,a)),(b,(x,j,a))])

/-- The actual inverse packed Y pair reads literal original physical
same-chirality site pairs. Positive and mirrored sites are distinct;
each of their two chirality pairs occurs once in pairIndices. -/
theorem initial_record_raw (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (k : PairSiteIndex (N:=N) P) :
    pullPolynomial (signedPhysicalEquiv P hP hN).symm
      (physicalSign P ∘ (signedPhysicalEquiv P hP hN).symm)
      (packedPairTerms (initialRecord P k)) =
    if k.1 then
      [rawPair (-1) true k.2.1.val 2 3 k.2.2,
       rawPair 1 false (midReflect 3 k.2.1.val) 0 1 k.2.2]
    else
      [rawPair 1 false k.2.1.val 0 1 k.2.2,
       rawPair (-1) true (midReflect 3 k.2.1.val) 2 3 k.2.2] := by
  rcases k with ⟨b,x,a⟩
  cases b <;>
    simp [initialRecord,packedPairTerms,pullPolynomial,pullSign,pullWord,rawPair,
      initialSign,pairFirst,pairSecond,signedPhysicalEquiv,componentEquiv,siteEquiv,
      physicalSign,spinSign,spinSwap,Equiv.swap_apply_def] <;> norm_num

/-- The actual inverse packed B pair likewise gives literal target
signed B=−a0†a1†+a2a3 on each physical site. -/
theorem mass_record_raw (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (k : PairSiteIndex (N:=N) P) :
    pullPolynomial (signedPhysicalEquiv P hP hN).symm
      (physicalSign P ∘ (signedPhysicalEquiv P hP hN).symm)
      (packedPairTerms (massRecord P k)) =
    if k.1 then
      [rawPair 1 false k.2.1.val 2 3 k.2.2,
       rawPair (-1) true (midReflect 3 k.2.1.val) 0 1 k.2.2]
    else
      [rawPair (-1) true k.2.1.val 0 1 k.2.2,
       rawPair 1 false (midReflect 3 k.2.1.val) 2 3 k.2.2] := by
  rcases k with ⟨b,x,a⟩
  cases b <;>
    simp [massRecord,packedPairTerms,pullPolynomial,pullSign,pullWord,rawPair,
      massSign,initialSign,pairFirst,pairSecond,signedPhysicalEquiv,componentEquiv,
      siteEquiv,physicalSign,spinSign,spinSwap,Equiv.swap_apply_def] <;> norm_num

end
end Paper.ActualMidpointPairRoster
#print axioms Paper.ActualMidpointPairRoster.actualPackedY_endcap
#print axioms Paper.ActualMidpointPairRoster.actualPackedB_endcap

#print axioms Paper.ActualMidpointPairRoster.actualY_pull
#print axioms Paper.ActualMidpointPairRoster.actualB_pull

#print axioms Paper.ActualMidpointPairRoster.initial_record_raw
#print axioms Paper.ActualMidpointPairRoster.mass_record_raw
