import ChargeLimit.SusceptibilityTriangle

/-! At each external order discard all the odd scalar estimates.
Only the nonzero even orders through k+2 have to be checked. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Susceptibility
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta append)
open Contact (C turn)
variable {N : ℕ+} {j : ℕ} {X : Grassmann N} {p q : Component N}

open ScalarMass (mean)
open Finite (IndexWindow)
variable {κ : SU2 → ℝ} {β : ℝ}

open Filter Ordered
open scoped Topology
open Separated (Slow Moments)
variable {P : Regulators} {k n : ℕ}

def EvenBounds (P : Regulators) (k : ℕ) :=
  ∀ i : ℕ, 0 < i → i ≤ k+2 → Even i → Bound P i

theorem odd_bound (h : P.Scaling) (hw : Window P) (hv : Volume P)
    (hl : Less P j) (ho : Odd j) : Bound P j := by
  apply (triangle h hv j 0 hl).mp
  apply vary (Slow.constant h 0)
  exact hw.mono fun n hn => (odd_entry (P.β n) h.cutoff hn ho).symm

theorem even_iff (h : P.Scaling) (hw : Window P) (k : ℕ) :
    Moments P k ↔ EvenBounds P k := by
  refine ⟨fun hm i _ hi _ => hm i hi,fun he => ?_⟩
  have hv := volume_of_second h hw (he 2 (by decide) (by omega) (by decide))
  intro i
  change i ≤ k+2 → Bound P i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases h0 : i = 0
    · subst i
      unfold Bound
      simp only [ScalarMass.mean_zero _ _ h.cutoff]
      exact Slow.constant h 1
    rcases Nat.even_or_odd i with hi' | hi'
    · exact he i (Nat.pos_of_ne_zero h0) hi hi'
    exact odd_bound h hw hv (fun t ht => ih t ht (ht.le.trans hi)) hi'

end ChargeLimit.Susceptibility
