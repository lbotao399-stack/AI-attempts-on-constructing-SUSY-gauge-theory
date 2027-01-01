import ActualLemma11SameLawComponentFactor432
import ActualOccupiedIncomingRegularCopies432
import ActualOccupiedComponentLiteralOccurrenceRoster432

/-! Verification client for the 3-module ManyFields171 top target cluster
(`ActualLemma11SameLawComponentFactor432`, `ActualOccupiedIncomingRegularCopies432`,
`ActualOccupiedComponentLiteralOccurrenceRoster432`) over the 228-module ported
`manyfields` closure and 93-module `project` (`Paper.*`/`YM.*`) closure.
Checks all 22 target theorem signatures from `CheckManyFields171.lean`;
`verify.py` dynamically appends axiom queries for every declaration
in `declarations.tsv`. -/

set_option autoImplicit false
noncomputable section

namespace ManyFields171Client
open Step17Source.Occupied.HardTwo XuGap.ActualGeneratedSeedGeometry851
  XuGap.Sprint19 XuGap.MagneticGrid MeasureTheory
open scoped BigOperators

/-! ## 1. `ActualLemma11SameLawComponentFactor432` (3 target theorems) -/

example (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
    {Seed K Optional : Type}
    [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
    (S : ActualFiniteGasSelection (Seed := Seed) (K := K) (Optional := Optional))
    (D : ActualSelectedGasKey S → ActualOutputDecoratedRead N M)
    (c : ActualComp N M L cutN S D)
    (v : ActualSelectedGasKey S) (hv : v ∈ c.1) :
    actualPhysicalComponentOf N M L cutN S D v = c :=
  actualVertexMemberComponent N M L cutN S D c v hv

example (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
    {Seed K Optional I G : Type}
    [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
    [DecidableEq I] [Fintype G] [DecidableEq G]
    (S : ActualFiniteGasSelection (Seed := Seed) (K := K) (Optional := Optional))
    (D : ActualSelectedGasKey S → ActualOutputDecoratedRead N M)
    (site : G → FSite N) (zread : ActualSelectedGasKey S → Finset I)
    (read : ActualSelectedGasKey S → Finset (ActualReferenceKey N M))
    (TagValue : ActualReferenceTag M → Type)
    (w : Windows I G)
    (hW : ∀ v i, i ∈ zread v → ∀ g, g ∈ w.patch i → site g ∈ (D v).fine.windowReads)
    (hR : ∀ v k, k ∈ read v →
      actualReferenceAnchor N M L cutN k ∈ projectedDecoratedSupport N M L cutN (D v))
    (factor : ActualVertexValue N M S zread read TagValue)
    (z : ActualUsedZ S zread → ℝ)
    (ref : ∀ i : ActualUsedR N M S read, actualUsedReferenceValue N M S read TagValue i) :
    actualFullSelectedFactorProduct N M S zread read TagValue factor z ref =
      ∏ c : ActualComp N M L cutN S D, actualLocalSelectedFactorProduct N M L cutN S D
        site zread read TagValue w hW hR factor c (fun i => z i.1) (fun i => ref i.1) :=
  actualSelectedFactorProductExact N M L cutN S D site zread read TagValue w hW hR factor z ref

example (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
    {Seed K Optional : Type}
    [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
    (S : ActualFiniteGasSelection (Seed := Seed) (K := K) (Optional := Optional))
    (D : ActualSelectedGasKey S → ActualOutputDecoratedRead N M)
    (read : ActualSelectedGasKey S → Finset (ActualReferenceKey N M))
    (TagValue : ActualReferenceTag M → Type)
    (base : ∀ i : ActualUsedR N M S read, actualUsedReferenceValue N M S read TagValue i)
    (c : ActualComp N M L cutN S D)
    (ref : ∀ i : ActualRFiber N M L cutN S D read c,
      actualUsedReferenceValue N M S read TagValue i.1)
    (i : ActualRFiber N M L cutN S D read c) :
    actualCompleteReferenceFiber N M L cutN S D read TagValue base c ref i.1 = ref i :=
  actualCompleteReferenceFiber_live N M L cutN S D read TagValue base c ref i

/-! ## 2. `ActualOccupiedIncomingRegularCopies432` (4 target theorems) -/

example {E Seed K Optional : Type} [Fintype E] [DecidableEq E]
    [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
    (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
    (mult : E → ℕ) (Bset : Finset Seed) (Kset : Finset K) (O : Finset Optional)
    (D : OccupiedKey mult Bset Kset O → ActualOutputDecoratedRead N M)
    (anchor : E → NativeSite M.val)
    (hAnchor : ∀ e i, anchor e ∈ projectedDecoratedSupport N M L cutN
      (D (actualIncomingCopyKey mult Bset Kset O e i)))
    (e : E) (i j : Fin (mult e)) :
    actualPhysicalComponentOf N M L cutN (OccupiedS mult Bset Kset O) D
      (actualIncomingCopyKey mult Bset Kset O e i) =
    actualPhysicalComponentOf N M L cutN (OccupiedS mult Bset Kset O) D
      (actualIncomingCopyKey mult Bset Kset O e j) :=
  actualIncomingCopiesOneComponent N M L cutN mult Bset Kset O D anchor hAnchor e i j

example {E Seed K Optional : Type} [Fintype E] [DecidableEq E]
    [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
    (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
    (mult : E → ℕ) (Bset : Finset Seed) (Kset : Finset K) (O : Finset Optional)
    (D : OccupiedKey mult Bset Kset O → ActualOutputDecoratedRead N M)
    (anchor : E → NativeSite M.val)
    (hAnchor : ∀ e i, anchor e ∈ projectedDecoratedSupport N M L cutN
      (D (actualIncomingCopyKey mult Bset Kset O e i)))
    (e : E) (hm : 0 < mult e) (c : OccupiedComp N M L cutN mult Bset Kset O D) :
    letI : DecidableEq (OccupiedComp N M L cutN mult Bset Kset O D) := Classical.decEq _
    actualIncomingCountAt N M L cutN mult Bset Kset O D e c =
      if actualPhysicalComponentOf N M L cutN (OccupiedS mult Bset Kset O) D
        (actualIncomingCopyKey mult Bset Kset O e ⟨0, hm⟩) = c then mult e else 0 :=
  actualIncomingCountAllOrZero N M L cutN mult Bset Kset O D anchor hAnchor e hm c

example {E Seed K Optional : Type} [Fintype E] [DecidableEq E]
    [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
    (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
    (mult : E → ℕ) (Bset : Finset Seed) (Kset : Finset K) (O : Finset Optional)
    (D : OccupiedKey mult Bset Kset O → ActualOutputDecoratedRead N M)
    (anchor : E → NativeSite M.val)
    (hAnchor : ∀ e i, anchor e ∈ projectedDecoratedSupport N M L cutN
      (D (actualIncomingCopyKey mult Bset Kset O e i)))
    (e : E) :
    (∏ c : OccupiedComp N M L cutN mult Bset Kset O D,
      (actualIncomingCountAt N M L cutN mult Bset Kset O D e c).factorial) =
    (mult e).factorial :=
  actualIncomingFactorialOnce N M L cutN mult Bset Kset O D anchor hAnchor e

example {E : Type} [Fintype E] (mult : E → ℕ) (a : E → ℂ) :
    (∏ i : ActualIncomingRegularCopy mult, a i.1) = ∏ e : E, (a e) ^ (mult e) :=
  actualIncomingCopyNumerator mult a

/-! ## 3. `ActualOccupiedComponentLiteralOccurrenceRoster432` (15 target theorems) -/

example {E Seed K Optional : Type} [Fintype E] [DecidableEq E]
    [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
    (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
    (mult : E → ℕ) (Bset : Finset Seed) (Kset : Finset K) (O : Finset Optional)
    (D : OccupiedKey mult Bset Kset O → ActualOutputDecoratedRead N M)
    (c : OccupiedComp N M L cutN mult Bset Kset O D)
    (i : ActualOldComponentPosition N M L cutN mult Bset Kset O D c) :
    actualOldComponentKey N M L cutN mult Bset Kset O D c i ∈ c.1 :=
  actualOldComponentKey_mem N M L cutN mult Bset Kset O D c i

example {E Seed K Optional : Type} [Fintype E] [DecidableEq E]
    [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
    (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
    (mult : E → ℕ) (Bset : Finset Seed) (Kset : Finset K) (O : Finset Optional)
    (D : OccupiedKey mult Bset Kset O → ActualOutputDecoratedRead N M)
    (c : OccupiedComp N M L cutN mult Bset Kset O D) :
    Function.Injective (actualOldComponentKey N M L cutN mult Bset Kset O D c) :=
  actualOldComponentKey_injective N M L cutN mult Bset Kset O D c

example {E Seed K Optional : Type} [Fintype E] [DecidableEq E]
    [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
    (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
    (mult : E → ℕ) (Bset : Finset Seed) (Kset : Finset K) (O : Finset Optional)
    (D : OccupiedKey mult Bset Kset O → ActualOutputDecoratedRead N M)
    (c : OccupiedComp N M L cutN mult Bset Kset O D)
    (v : OccupiedKey mult Bset Kset O) (hv : v ∈ c.1) :
    ∃ i, actualOldComponentKey N M L cutN mult Bset Kset O D c i = v :=
  actualOldComponentKey_complete N M L cutN mult Bset Kset O D c v hv

example {E Seed K Optional : Type} [Fintype E] [DecidableEq E]
    [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
    (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
    (mult : E → ℕ) (Bset : Finset Seed) (Kset : Finset K) (O : Finset Optional)
    (D : OccupiedKey mult Bset Kset O → ActualOutputDecoratedRead N M)
    (c : OccupiedComp N M L cutN mult Bset Kset O D) :
    Function.Injective (actualOldOccurrenceNumber N M L cutN mult Bset Kset O D c) :=
  actualOldOccurrenceNumber_injective N M L cutN mult Bset Kset O D c

example {E Seed K Optional : Type} [Fintype E] [DecidableEq E]
    [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
    (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
    (mult : E → ℕ) (Bset : Finset Seed) (Kset : Finset K) (O : Finset Optional)
    (D : OccupiedKey mult Bset Kset O → ActualOutputDecoratedRead N M)
    (c : OccupiedComp N M L cutN mult Bset Kset O D) :
    (actualOldOccurrenceIDs N M L cutN mult Bset Kset O D c).length = c.1.card :=
  actualOldOccurrenceIDs_length N M L cutN mult Bset Kset O D c

example {E Seed K Optional : Type} [Fintype E] [DecidableEq E]
    [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
    (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
    (mult : E → ℕ) (Bset : Finset Seed) (Kset : Finset K) (O : Finset Optional)
    (D : OccupiedKey mult Bset Kset O → ActualOutputDecoratedRead N M)
    (c : OccupiedComp N M L cutN mult Bset Kset O D) :
    (actualOldOccurrenceIDs N M L cutN mult Bset Kset O D c).Nodup :=
  actualOldOccurrenceIDs_nodup N M L cutN mult Bset Kset O D c

example {E Seed K Optional : Type} [Fintype E] [DecidableEq E]
    [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
    (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
    (mult : E → ℕ) (Bset : Finset Seed) (Kset : Finset K) (O : Finset Optional)
    (D : OccupiedKey mult Bset Kset O → ActualOutputDecoratedRead N M)
    (c : OccupiedComp N M L cutN mult Bset Kset O D)
    (i : ActualOldComponentPosition N M L cutN mult Bset Kset O D c) :
    actualOldOccurrenceReads N M L cutN mult Bset Kset O D c i ⊆
      actualSelectedGasComponentSupport N M L cutN (OccupiedS mult Bset Kset O) D c.1 :=
  actualOldOccurrenceReads_sub N M L cutN mult Bset Kset O D c i

example {E Seed K Optional : Type} [Fintype E] [DecidableEq E]
    [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
    (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
    (mult : E → ℕ) (Bset : Finset Seed) (Kset : Finset K) (O : Finset Optional)
    (D : OccupiedKey mult Bset Kset O → ActualOutputDecoratedRead N M)
    (c : OccupiedComp N M L cutN mult Bset Kset O D)
    (e f : E) (h : e ≠ f) :
    Disjoint (actualOldExponentialPositions N M L cutN mult Bset Kset O D c e)
      (actualOldExponentialPositions N M L cutN mult Bset Kset O D c f) :=
  actualOldExponentialPositions_disjoint N M L cutN mult Bset Kset O D c e f h

example {E Seed K Optional : Type} [Fintype E] [DecidableEq E]
    [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
    (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
    (mult : E → ℕ) (Bset : Finset Seed) (Kset : Finset K) (O : Finset Optional)
    (D : OccupiedKey mult Bset Kset O → ActualOutputDecoratedRead N M)
    (c : OccupiedComp N M L cutN mult Bset Kset O D) (e : E) :
    (actualOldExponentialPositions N M L cutN mult Bset Kset O D c e).card =
      actualIncomingCountAt N M L cutN mult Bset Kset O D e c :=
  actualOldExponentialCard N M L cutN mult Bset Kset O D c e

example {E Seed K Optional : Type} [Fintype E] [DecidableEq E]
    [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
    (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
    (mult : E → ℕ) (Bset : Finset Seed) (Kset : Finset K) (O : Finset Optional)
    (D : OccupiedKey mult Bset Kset O → ActualOutputDecoratedRead N M)
    (c : OccupiedComp N M L cutN mult Bset Kset O D) (e : E) :
    (actualFirstExponentGroup N M L cutN mult Bset Kset O D c e).card =
      actualIncomingCountAt N M L cutN mult Bset Kset O D e c :=
  actualFirstExponentGroup_card N M L cutN mult Bset Kset O D c e

example {E Seed K Optional : Type} [Fintype E] [DecidableEq E]
    [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
    (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
    (mult : E → ℕ) (Bset : Finset Seed) (Kset : Finset K) (O : Finset Optional)
    (D : OccupiedKey mult Bset Kset O → ActualOutputDecoratedRead N M)
    (c : OccupiedComp N M L cutN mult Bset Kset O D) :
    (actualFirstExponentialGroups N M L cutN mult Bset Kset O D c).Pairwise Disjoint :=
  actualFirstExponentialGroups_disjoint N M L cutN mult Bset Kset O D c

example {E Seed K Optional : Type} [Fintype E] [DecidableEq E]
    [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
    (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
    (mult : E → ℕ) (Bset : Finset Seed) (Kset : Finset K) (O : Finset Optional)
    (D : OccupiedKey mult Bset Kset O → ActualOutputDecoratedRead N M)
    (c : OccupiedComp N M L cutN mult Bset Kset O D) :
    ((actualFirstExponentialGroups N M L cutN mult Bset Kset O D c).map
      (fun g => (g.card.factorial : ℂ)⁻¹)).prod =
    ∏ e : E, ((actualIncomingCountAt N M L cutN mult Bset Kset O D e c).factorial : ℂ)⁻¹ :=
  actualFirstExponentialGroups_factorial N M L cutN mult Bset Kset O D c

example {E Seed K Optional Label : Type} [Fintype E] [DecidableEq E]
    [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
    (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
    (mult : E → ℕ) (Bset : Finset Seed) (Kset : Finset K) (O : Finset Optional)
    (D : OccupiedKey mult Bset Kset O → ActualOutputDecoratedRead N M)
    (c : OccupiedComp N M L cutN mult Bset Kset O D)
    (labels : OccupiedKey mult Bset Kset O → Finset Label) :
    (actualOldMarkedInput N M L cutN mult Bset Kset O D c labels).length =
      (actualOldMarkedPositions N M L cutN mult Bset Kset O D c labels).card :=
  actualOldMarkedInput_length N M L cutN mult Bset Kset O D c labels

example {E Seed K Optional Label : Type} [Fintype E] [DecidableEq E]
    [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
    (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
    (mult : E → ℕ) (Bset : Finset Seed) (Kset : Finset K) (O : Finset Optional)
    (D : OccupiedKey mult Bset Kset O → ActualOutputDecoratedRead N M)
    (c : OccupiedComp N M L cutN mult Bset Kset O D)
    (labels : OccupiedKey mult Bset Kset O → Finset Label) :
    ∀ I ∈ actualOldMarkedInput N M L cutN mult Bset Kset O D c labels, I.Nonempty :=
  actualOldMarkedInput_nonempty N M L cutN mult Bset Kset O D c labels

example {E Seed K Optional Label : Type} [Fintype E] [DecidableEq E]
    [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
    (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
    (mult : E → ℕ) (Bset : Finset Seed) (Kset : Finset K) (O : Finset Optional)
    (D : OccupiedKey mult Bset Kset O → ActualOutputDecoratedRead N M)
    (c : OccupiedComp N M L cutN mult Bset Kset O D)
    (labels : OccupiedKey mult Bset Kset O → Finset Label)
    (hLegal : ∀ i j : ActualOldComponentPosition N M L cutN mult Bset Kset O D c, i ≠ j →
      Disjoint (labels (actualOldComponentKey N M L cutN mult Bset Kset O D c i))
               (labels (actualOldComponentKey N M L cutN mult Bset Kset O D c j))) :
    (actualOldMarkedInput N M L cutN mult Bset Kset O D c labels).Pairwise Disjoint :=
  actualOldMarkedInput_pairwise N M L cutN mult Bset Kset O D c labels hLegal

end ManyFields171Client
end
