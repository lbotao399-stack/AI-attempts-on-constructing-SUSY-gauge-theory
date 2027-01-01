import ColumnTwist.AtBra

/-! The exact arbitrary-suffix contact identity separates every
filled-bra row coordinate. It does not identify full matrices or
arbitrary unintegrated chronological arrays. -/
noncomputable section
open TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 PairedWords LatticeCharacter
open OrderedIndex LatticeDag.Ordered
open LatticeGap (Obs Raw polyAt)
open scoped BigOperators ComplexConjugate Matrix
namespace ColumnTwist

theorem actualOldMatrixUnitSuffix432 {S:Type}[Fintype S][DecidableEq S]
    (M:Matrix S S ℂ)(r s:S):
    (M*(fun i j=>if i=s ∧ j=r then (1:ℂ) else 0)) r r=M r s:=by
  rw [Matrix.mul_apply,Finset.sum_eq_single s]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem actualOldFilledRowSeparation432 {S:Type}[Fintype S][DecidableEq S]
    (M N:Matrix S S ℂ)(r:S)
    (h:∀K:Matrix S S ℂ,(M*K) r r=(N*K) r r)(s:S):
    M r s=N r s:=by
  have he:=h (fun i j=>if i=s∧j=r then 1 else 0)
  rw [actualOldMatrixUnitSuffix432,actualOldMatrixUnitSuffix432] at he
  exact he

variable {n:ℕ}[NeZero n]

theorem actualOldOrderedFullQuarterRow432 (P:Obs n)(s:State (Slot n)):
    turn (readObs (vacuumF n) true (order P)) occupation s=
      readObs (vacuumF n) true (order (twist n Complex.I P)) occupation s:=by
  apply actualOldFilledRowSeparation432
  intro K
  exact rotate_contact P K

theorem actualOldOrderedPhysicalQuarterRow432 (a:ℝ)(U:Config n)(x:Site n)(P:Raw)
    (s:State (Slot n)):
    turn (readObs (vacuumF n) true (order (polyAt a U x P))) occupation s=
      readObs (vacuumF n) true (order (polyAt a U x (rawQuarter P))) occupation s:=by
  apply actualOldFilledRowSeparation432
  intro K
  exact contact_at a U x P K

theorem actualOldOrderedFullQuarterRowEigen432 (P:Obs n)(z:ℂ)
    (h:twist n Complex.I P=z•P)(s:State (Slot n))
    (hne:readObs (vacuumF n) true (order P) occupation s≠0):
    phase (occupation (n:=n))*conj (phase s)=z:=by
  have he:=actualOldOrderedFullQuarterRow432 P s
  rw [h,map_smul,map_smul,at_state,Matrix.smul_apply,smul_eq_mul] at he
  apply mul_right_cancel₀ hne
  calc
    _=phase (occupation (n:=n))*readObs (vacuumF n) true (order P) occupation s*conj (phase s):=by ring
    _=_:=he

end ColumnTwist
