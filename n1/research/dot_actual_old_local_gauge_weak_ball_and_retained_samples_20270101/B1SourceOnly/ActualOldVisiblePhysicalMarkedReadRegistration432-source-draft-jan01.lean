import ActualOldVisiblePhysicalSampleFromMarkedBank432

/-! The exact retained sample registration is per actual incoming/origin charge
piece and common-d menu item. It can have a different finite numbered physical
bank/stencil roster at each item; no global finite list of all probes is assumed.
The value registered is the original bare sample, and not its projected reading. -/
noncomputable section
open scoped BigOperators
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Marked
open XuGap.ActualExteriorCoefficientRead851
open OrderedIndex WeightTurn
namespace ActualOldVisiblePhysical432

structure ActualBareMarkedRead (value eigen : ℂ) (l : ReadingFit.Word) where
  E : Type
  O : Type
  J : Type
  [finiteE : Fintype E]
  [orderE : LinearOrder E]
  [finiteO : Fintype O]
  [orderO : LinearOrder O]
  [finiteJ : Fintype J]
  q : E → ZMod 4
  ch : O → ZMod 4
  F : J → Finset E → CoeffExt (Out := O)
  e : E
  o : J → Finset O
  s : J → ℂ
  grade : ∀ j, actualOldMarkedBankGrade432 q ch (F j)
  eigen_eq : actualOldQuarterCharacter432 (q e) = eigen
  value_eq : value = ∑ j, s j * actualOldMarkedOneLabelArray432 (F j) e (o j)
  slot : ∀ j, s j ≠ 0 →
    (∑ i ∈ o j, ch i) = (l.map actualReadingFitAtomCharge432).sum

theorem ActualBareMarkedRead.zero {value eigen : ℂ} {l : ReadingFit.Word}
    (R : ActualBareMarkedRead value eigen l) (h : eigen ≠ ReadingFit.phase l) :
    value = 0 := by
  letI := R.finiteE
  letI := R.orderE
  letI := R.finiteO
  letI := R.orderO
  letI := R.finiteJ
  apply actualRetainedBareSampleMismatchFromSlotCharge432 R.q R.ch R.F R.e R.o R.s
    R.grade value l R.value_eq R.slot
  rwa [R.eigen_eq]

variable {d : ℕ}

/-- Every original incoming n, including lower ones, is evaluated on the same
complete retained d menu at each physical release. No sample test is added
for an unretained input or a nonphysical Raw direction. -/
def actualIncomingFromMarkedRead432 (S : Layer Field d)
    (spin : S.tests.spin = quarter)
    (parts : ∀ n (p : 0 < n) (h : n ≤ d) k,
      ChargeParts (quarter n) (Module.finBasis ℂ (Field n) k))
    (read : ∀ n (p : 0 < n) (h : n ≤ d) k j a α l,
      retain true d (S.tests.orders a) α l →
      ActualBareMarkedRead
        (S.tests.sample a (S.incoming n ((parts n p h k).piece j) α) l)
        ((parts n p h k).eigenvalue j) l) : ActualIncoming S where
  spin := spin
  parts := parts
  zero := fun n p h k j a α l r hm => (read n p h k j a α l r).zero hm

/-- The start uses the literal native origin (averaged covered field),
not a representative raw insertion chosen independently of that origin. -/
def actualOriginFromMarkedRead432 (A : Start d)
    (incoming : ActualIncoming A.level) (lift : WeightTurn.Lift A.lift)
    (parts : ∀ k, ChargeParts (rawQuarter : Module.End ℂ Raw)
      (VisibleFlow.origin A (roster d k)))
    (read : ∀ k j a α l, retain true d (A.level.tests.orders a) α l →
      ActualBareMarkedRead
        (A.level.tests.sample a (A.transfer d ((parts k).piece j) α) l)
        ((parts k).eigenvalue j) l) : ActualOrigin A where
  incoming := incoming
  lift := lift
  parts := parts
  zero := fun k j a α l r hm => (read k j a α l r).zero hm

end ActualOldVisiblePhysical432
