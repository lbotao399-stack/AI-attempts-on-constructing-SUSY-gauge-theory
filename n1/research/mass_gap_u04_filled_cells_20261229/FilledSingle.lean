import XuGap.FilledRadius
import XuGap.FilledFibres

/-!
# From one group at a time to all groups in the torus

An input inequality on one set of original labels is used at
cover three. Only the number of possible sets at a *given*
root and cover enters the bound.
-/

noncomputable section
open Real
namespace XuGap.Filled

variable {Λ ι : Type} [DecidableEq Λ]

def onShell (s : Finset ι) (x : ι → Entry Λ) (n : ℕ) : Finset ι :=
  s.filter fun i => (x i).cover = n

def choices (s : Finset ι) (x : ι → Entry Λ) (n : ℕ) : Finset (Finset Λ) :=
  (onShell s x n).image fun i => (x i).labels

/-- Root-local hypotheses. The first cap is on the number of possible
sets of labels, the second on the total cost with that set. -/
structure Singles (s : Finset ι) (x : ι → Entry Λ) (G C H a : ℝ) : Prop where
  labels : ∀ i ∈ s, (x i).labels.Nonempty
  count : ∀ n, ((choices s x n).card : ℝ) ≤ G * (1 + (n:ℝ)) ^ 4
  raw : ∀ n, ∀ I ∈ choices s x n,
    ∑ i ∈ onShell s x n with (x i).labels = I, price 1 3 (x i)
      ≤ C * exp (I.card * (H - a))

theorem Singles.local_sum {s : Finset ι} {x : ι → Entry Λ}
    {r ρ G C H a : ℝ} (d : Singles s x G C H a)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (ha : 0 ≤ a)
    (hr' : r ≤ ρ * exp (-H)) (hG : 0 ≤ G) (hC : 0 ≤ C) :
    ∑ i ∈ s, price r 2 (x i) ≤ (G * C * shell) * ρ * exp (-a) := by
  rw [show (G * C * shell) * ρ * exp (-a) =
    (G * (C * (ρ * exp (-a)))) * shell by ring]
  apply sum_shells s (fun i => (x i).cover) _ (by positivity)
  intro n _
  rw [show G * (C * (ρ * exp (-a))) * ((1 + (n:ℝ))^4 * exp (-(n:ℝ))) =
    G * (1+(n:ℝ))^4 * (C * (ρ * exp (-a)) * exp (-(n:ℝ))) by ring]
  refine fibres_const (onShell s x n) (fun i => (x i).labels) _ (by positivity) (d.count n) ?_
  intro I hI
  have hne : I.Nonempty := by
    rcases Finset.mem_image.mp hI with ⟨i, hi, rfl⟩
    exact d.labels i (Finset.mem_filter.mp hi).1
  refine same_price _ x I n hr hρ hρ' ha hr' hC hne ?_ (d.raw n I hI)
  intro i hi
  rcases Finset.mem_filter.mp hi with ⟨his, hie⟩
  exact ⟨hie, (Finset.mem_filter.mp his).2⟩

#print axioms XuGap.Filled.onShell
#print axioms XuGap.Filled.choices
#print axioms XuGap.Filled.Singles
#print axioms XuGap.Filled.Singles.local_sum

end XuGap.Filled
