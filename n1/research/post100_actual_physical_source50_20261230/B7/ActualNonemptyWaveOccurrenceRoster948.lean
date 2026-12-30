import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! Exact positive expansion on distinct physical OCCURRENCE positions,
not values of equal native slots. A contracted sender may change its own
kernel while the acceptance remains the same original occurrence. -/
noncomputable section
open scoped BigOperators
namespace LatticeGap.ActualNonemptyWaveOccurrenceRoster948
variable {ι : Type*} [DecidableEq ι]

def choiceWeight (s t : Finset ι) (a δ : ι → ℝ) : ℝ :=
  (∏ i ∈ t, δ i) * (∏ i ∈ s \ t, a i)

def nonemptySum (s : Finset ι) (a δ : ι → ℝ) : ℝ :=
  ∑ t ∈ s.powerset.erase ∅, choiceWeight s t a δ

theorem exact_changed_subset (s : Finset ι) (a δ : ι → ℝ) :
    nonemptySum s a δ = (∏ i ∈ s, (a i + δ i)) - ∏ i ∈ s, a i := by
  have h0 : (∅ : Finset ι) ∈ s.powerset := by simp
  have h := Finset.sum_erase_add s.powerset (fun t => choiceWeight s t a δ) h0
  have hh : (∑ t ∈ s.powerset, choiceWeight s t a δ) =
      ∏ i ∈ s, (a i+δ i) := by
    simpa [choiceWeight,add_comm] using (Finset.prod_add δ a s).symm
  have he : choiceWeight s ∅ a δ = ∏ i ∈ s, a i := by simp [choiceWeight]
  change nonemptySum s a δ + choiceWeight s ∅ a δ = (∑ t ∈ s.powerset, choiceWeight s t a δ) at h
  rw [he,hh] at h
  exact eq_sub_of_add_eq h

theorem uniform_changed_subset (s : Finset ι) (a δ : ℝ) :
    nonemptySum s (fun _ => a) (fun _ => δ) = (a+δ)^s.card-a^s.card := by
  rw [exact_changed_subset]
  simp

theorem changed_pow_succ_le (a δ : ℝ) (ha : 0 ≤ a) (hδ : 0 ≤ δ) (n : ℕ) :
    (a+δ)^(n+1)-a^(n+1) ≤ (n+1:ℝ)*δ*(a+δ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hab : 0 ≤ a+δ := add_nonneg ha hδ
    have hp : a^(n+1) ≤ (a+δ)^(n+1) :=
      pow_le_pow_left₀ ha (by linarith) _
    calc
      _ = (a+δ)*((a+δ)^(n+1)-a^(n+1))+δ*a^(n+1) := by
        simp only [Nat.succ_eq_add_one,pow_succ]
        ring
      _ ≤ (a+δ)*((n+1:ℝ)*δ*(a+δ)^n)+δ*(a+δ)^(n+1) :=
        add_le_add (mul_le_mul_of_nonneg_left ih hab) (mul_le_mul_of_nonneg_left hp hδ)
      _ = _ := by simp only [Nat.cast_succ,pow_succ]; ring

/-- Actual signed payloads indexed by the same nonempty subsets:
triangle bound uses their corresponding weights, not division by an
individual possibly zero original amplitude. -/
theorem payload_changed_bound (s : Finset ι) (a δ : ℝ)
    (f : Finset ι → ℝ)
    (h : ∀ t ∈ s.powerset.erase ∅,
      |f t| ≤ choiceWeight s t (fun _ => a) (fun _ => δ)) :
    (∑ t ∈ s.powerset.erase ∅, |f t|) ≤ (a+δ)^s.card-a^s.card := by
  rw [←uniform_changed_subset s a δ]
  exact Finset.sum_le_sum h

#print axioms exact_changed_subset
#print axioms uniform_changed_subset
#print axioms changed_pow_succ_le
#print axioms payload_changed_bound
end LatticeGap.ActualNonemptyWaveOccurrenceRoster948
end
