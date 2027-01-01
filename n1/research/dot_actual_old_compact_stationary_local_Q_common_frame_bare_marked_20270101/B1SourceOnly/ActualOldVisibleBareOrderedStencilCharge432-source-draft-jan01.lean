import ActualOldVisiblePhysicalMarkedReadRegistration432

/-! Bare unprojected ordered spinor word evaluation. The test functional
on each outgoing signed slot is the genuine raw one-chirality test,
not the full uncentered raw column. Ordered exterior contraction may
produce a determinant; expand its terms with numbered permutations
and keep their actual signs. Repeated physical slots are zero, not
additional independent labels. -/
noncomputable section
open scoped BigOperators
open ReadingFit
namespace ActualOldVisiblePhysical432

variable {O : Type*} [Fintype O] [DecidableEq O]
variable (ch : O → ZMod 4)

/-- A live ordered bare test term chooses one distinct outgoing physical
slot for each test position. Every occurrence retains the original
unprojected test's spinor charge. No assumption on color or derivative
indices, and no use of P's projected matrix. -/
theorem orderedBareSlots_charge432
    (l : ReadingFit.Word) (w : List O) (o : Finset O)
    (hN : w.Nodup) (hO : w.toFinset = o)
    (hRead : List.Forall₂ (fun p i => ch i = actualReadingFitAtomCharge432 p) l w) :
    (∑ i ∈ o, ch i) = (l.map actualReadingFitAtomCharge432).sum := by
  rw [← hO, List.sum_toFinset ch hN]
  clear hO hN o
  induction hRead with
  | nil => rfl
  | @cons p i l w h ih hi =>
      simp only [List.map_cons,List.sum_cons]
      rw [h,hi]

/-- Original finite determinant/stencil expansion indexed by actual
numbered terms. The coefficient may contain original scalar oriented
path, normalization and derivative factors. The physical input owner
and all actual graph/guard/read sidecars stay in the individual bank.
Only a live coefficient requires the slot-charge receipt. -/
theorem orderedBareStencil_liveCharge432
    {J : Type*} (l : ReadingFit.Word) (o : J → Finset O)
    (s : J → ℂ) (w : J → List O)
    (hN : ∀ j, s j ≠ 0 → (w j).Nodup)
    (hO : ∀ j, s j ≠ 0 → (w j).toFinset = o j)
    (hRead : ∀ j, s j ≠ 0 →
      List.Forall₂ (fun p i => ch i = actualReadingFitAtomCharge432 p) l (w j)) :
    ∀ j, s j ≠ 0 →
      (∑ i ∈ o j, ch i) = (l.map actualReadingFitAtomCharge432).sum :=
  fun j hj => orderedBareSlots_charge432 ch l (w j) (o j)
    (hN j hj) (hO j hj) (hRead j hj)

/-- Numerical vanishing of each wrong-spin bare test factor supplies
the local charge receipt via a nonzero full ordered scalar product.
The separate scalar amplitude may vanish or contain physical path
and normalization factors, so structural terms are never pruned. -/
theorem liveBareTestWord_fromFactors432
    (l : ReadingFit.Word) (w : List O) (f : ReadingFit.Atom → O → ℂ)
    (hWeight : ∀ p i, ch i ≠ actualReadingFitAtomCharge432 p → f p i = 0)
    (hLen : l.length = w.length)
    (hLive : (List.zipWith f l w).prod ≠ 0) :
    List.Forall₂ (fun p i => ch i = actualReadingFitAtomCharge432 p) l w := by
  induction l generalizing w with
  | nil =>
      cases w with
      | nil => exact .nil
      | cons i w => simp at hLen
  | cons p l ih =>
      cases w with
      | nil => simp at hLen
      | cons i w =>
          have hHead : f p i ≠ 0 := by
            intro he
            exact hLive (by simp [he])
          have hTail : (List.zipWith f l w).prod ≠ 0 := by
            intro he
            exact hLive (by simp [he])
          refine .cons ?_ (ih w (by simpa using hLen) hTail)
          by_contra h
          exact hHead (hWeight p i h)

end ActualOldVisiblePhysical432
