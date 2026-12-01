import Lean

namespace WardTruncation

/--
A finite scalar kernel represented by its coefficients, with a Boolean marking
the offsets to be retained. The anchor coefficient is represented separately
and is always retained. The physical choice of cutoff is not part of this lemma.
-/
abbrev Offsets := List (Bool × Int)

def kept (xs : Offsets) : List Int :=
  xs.filterMap fun (retain, coefficient) =>
    if retain then some coefficient else none

def omitted (xs : Offsets) : List Int :=
  xs.filterMap fun (retain, coefficient) =>
    if retain then none else some coefficient

theorem sum_partition (xs : Offsets) :
    (kept xs).sum + (omitted xs).sum = (xs.map Prod.snd).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨retain, coefficient⟩ := x
    cases retain <;> simp [kept, omitted, List.sum_cons] at ih ⊢ <;> omega

/-- Folding the omitted coefficients into the anchor preserves the zero moment. -/
theorem corrected_sum (anchor : Int) (xs : Offsets)
    (h : anchor + (xs.map Prod.snd).sum = 0) :
    ((anchor + (omitted xs).sum) :: kept xs).sum = 0 := by
  have hp := sum_partition xs
  simp only [List.sum_cons]
  omega

/-- A concrete case where dropping the omitted coefficient breaks the cancellation. -/
example : ((-7 : Int) :: kept [(true, 2), (false, 5)]).sum = -5 := by decide

example :
    ((-7 + (omitted [(true, 2), (false, 5)]).sum) ::
      kept [(true, 2), (false, 5)]).sum = 0 :=
  corrected_sum (-7) [(true, 2), (false, 5)] (by decide)

/-- A list of omitted coefficients together with the corresponding signal values. -/
abbrev OmittedSamples := List (Int × Int)

def omittedContribution (xs : OmittedSamples) : Int :=
  (xs.map fun x => x.1 * x.2).sum

def omittedMoment (xs : OmittedSamples) : Int :=
  (xs.map Prod.fst).sum

def omittedMass (xs : OmittedSamples) : Nat :=
  (xs.map fun x => x.1.natAbs).sum

def centeredContribution (anchorSignal : Int) (xs : OmittedSamples) : Int :=
  (xs.map fun x => x.1 * (x.2 - anchorSignal)).sum

/-- The corrected output differs from the original by the centered omitted contribution. -/
theorem corrected_output_identity (anchorSignal originalAnchor retained : Int)
    (xs : OmittedSamples) :
    (originalAnchor * anchorSignal + retained + omittedContribution xs) -
      ((originalAnchor + omittedMoment xs) * anchorSignal + retained) =
    centeredContribution anchorSignal xs := by
  induction xs with
  | nil =>
    simp [omittedContribution, omittedMoment, centeredContribution]
  | cons x xs ih =>
    simp only [omittedContribution, omittedMoment, centeredContribution,
      List.map_cons, List.sum_cons, Int.add_mul, Int.mul_sub] at ih ⊢
    omega

/-- The weighted error is at most twice the signal bound times the omitted mass. -/
theorem centered_error_bound (anchorSignal : Int) (xs : OmittedSamples) (M : Nat)
    (hAnchor : anchorSignal.natAbs ≤ M)
    (hSamples : ∀ x ∈ xs, x.2.natAbs ≤ M) :
    (centeredContribution anchorSignal xs).natAbs ≤ (2 * M) * omittedMass xs := by
  induction xs with
  | nil => simp [centeredContribution, omittedMass]
  | cons x xs ih =>
    have hHead := hSamples x (by simp)
    have hTail := ih fun y hy => hSamples y (by simp [hy])
    have hDiff : (x.2 - anchorSignal).natAbs ≤ 2 * M := by
      have h := Int.natAbs_add_le x.2 (-anchorSignal)
      rw [Int.natAbs_neg] at h
      omega
    have hTerm : (x.1 * (x.2 - anchorSignal)).natAbs ≤ (2 * M) * x.1.natAbs := by
      rw [Int.natAbs_mul, Nat.mul_comm (2 * M)]
      exact Nat.mul_le_mul_left _ hDiff
    simp only [centeredContribution, omittedMass, List.map_cons, List.sum_cons]
    rw [Nat.mul_add]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add hTerm hTail)

/-- A one-offset example saturates the factor two. -/
example : (centeredContribution (-1) [(3, 1)]).natAbs = 6 := by decide

#print axioms corrected_sum
#print axioms corrected_output_identity
#print axioms centered_error_bound

end WardTruncation
