import ActualOldOccupiedPhysicalGuardedPrior432
import ActualOldIncomingRawFlagBadMeasurable432

/-! Actual principal margin receiver on the SAME current
physical chart. The product nonzero means every true complete
ordered regular/indicator input is on its chosen strict small
noise support. Original Lemma10.8 must be supplied on each
actual incident face and each actual chart protector, not a
global intact-sector flag equality. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{I RR E K:Type}[Fintype I][DecidableEq I][Fintype RR]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)(mult:E→ℕ)
local notation "Copy"=>Σe:E,Fin(mult e)
local notation "Used"=>A.used
variable (R:ActualOldOccupiedPriorGuardGeometry432 A mult (K:=K))
variable (χhard χint:Link N.val→ℝ→ℝ)(small tIn:ℝ)

/-- Literal complete possible incident face set for the incoming
E good predicate. No pruning after negative tests. -/
def actualOldOccupiedEFlagFaces432(c:Copy):Finset (RegisteredFace N.val):=by
  classical
  exact Finset.univ.filter (fun p=>
    ∃x∈R.ESupport c,x∈actualOldIncomingFaceVertices432 p)

theorem actualOldOccupiedIntNonzeroAllSmall432(c:Copy)(z:Used→ℝ)
    (hSupport:∀e a,χint e a≠0→a≤small)
    (h:actualOldOccupiedIntProduct432 A χint (R.Eint c) z≠0):
    ∀e∈R.Eint c,actualOldOccupiedUsedNoiseRadius432 A z e≤small:=by
  classical
  intro e he
  apply hSupport
  intro hz
  apply h
  unfold actualOldOccupiedIntProduct432
  exact Finset.prod_eq_zero he hz

/-- Physical per-face Lemma10.8 receipt: the exact current
raw plaquette is on strict-good margin. It costs nothing
on untested outside sites, and no Borel derivative. -/
theorem actualOldOccupiedPhysicalPrincipalMargin432
    (hSupport:∀e a,χint e a≠0→a≤small)
    (hFace:∀c:Copy,R.remote c=true→∀z:Used→ℝ,
      (∀e∈R.Eint c,actualOldOccupiedUsedNoiseRadius432 A z e≤small)→
      ∀p∈actualOldOccupiedEFlagFaces432 A mult R c,
      chord (plaquetteGroup (A.rawNative z) p.1 (orderedFaceAxis p.2 0)
        (orderedFaceAxis p.2 1))≤tIn)
    (hHard:∀c:Copy,R.remote c=true→∀z:Used→ℝ,
      (∀e∈R.Eint c,actualOldOccupiedUsedNoiseRadius432 A z e≤small)→
      ∀e∈R.Ehard c,χhard e (actualOldOccupiedHeldPhysicalRadius432 A z e)=1):
    ∀c z,R.remote c=true→
      actualOldOccupiedIntProduct432 A χint (R.Eint c) z≠0→
      actualOldOccupiedIncomingGood432 (A.rawNative z) tIn (R.ESupport c)=true∧
      actualOldOccupiedHardProduct432 A χhard (R.Ehard c) z=1:=by
  classical
  intro c z hr hi
  have hs:=actualOldOccupiedIntNonzeroAllSmall432 A mult R χint small c z hSupport hi
  refine ⟨?_,?_⟩
  · unfold actualOldOccupiedIncomingGood432
    simp only [decide_eq_true_eq]
    intro x hx
    unfold actualOldIncomingFlagBad432
    simp only [decide_eq_false_iff_not]
    rintro ⟨p,hp,hbad⟩
    have hmem:p∈actualOldOccupiedEFlagFaces432 A mult R c:=by
      simp [actualOldOccupiedEFlagFaces432,Exists.intro x ⟨hx,hp⟩]
    exact (not_lt_of_ge (hFace c hr z hs p hmem)) hbad
  · unfold actualOldOccupiedHardProduct432
    exact Finset.prod_eq_one (fun e he=>hHard c hr z hs e he)

end
end Step17Source.Occupied.Marked