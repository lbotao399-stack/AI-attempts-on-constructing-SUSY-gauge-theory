import RadiusOrder
import RadiusSlot
import RateUnion

/-!
# Exchange arbitrary ordered products with the charge limits

The maximum is chosen afresh at each step. No order is imposed on the
positions of the growing radii. The cost B and the local set may change
as soon as a slot has been replaced.
-/
noncomputable section
open Filter
open scoped Filter
namespace LocalCharge
variable {I E : Type} [AddCommGroup E] [Module ℂ E]

variable {κ : Type} [DecidableEq κ] {P : Gauge E} {f : Filter I} {Ω : E}
    {r : I → ℝ} {A G : κ → Family I E} {σ : I → κ → ℕ} {w : List κ}

def Stage (P : Gauge E) (f : Filter I) (r : I → ℝ) (Ω : E) (A G : κ → Family I E)
    (w : List κ) (σ : I → κ → ℕ) (s : Finset κ) (j : κ) : Prop :=
  let g := f ⊓ 𝓟 (wins σ s j)
  ∃ (B : I → ℝ) (L : Set (Family I E)),
    Step P g B r Ω L (A j - G j) ∧
    ∀ y ∈ w, y ≠ j → Safe P g B L Ω (pick A G s y)

theorem exchange (nd : w.Nodup) {S : Finset κ}
    (diff : ∀ᶠ i in f, Set.InjOn (σ i) (S : Set κ)) (hr : ∀ᶠ i in f, 0 ≤ r i)
    (step : ∀ s ⊆ S, ∀ j ∈ s, Stage P f r Ω A G w σ s j) :
    P.Small f (fun _ => 1) r (fun i => run A G S w Ω i - run A G ∅ w Ω i) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · apply Gauge.Small.cover S (wins σ S) hr (winners σ S ne diff)
      intro j hj
      obtain ⟨B,L,h,rest⟩ := step S (Finset.Subset.refl _) j hj
      have single := (one_slot hj h nd rest).discard
      have d : ∀ᶠ i in f, Set.InjOn (σ i) (↑(S.erase j) : Set κ) :=
        diff.mono fun _ di => di.mono (Finset.erase_subset _ _)
      have tail := ih (S.erase j) (Finset.erase_ssubset hj) d
        (fun s sub => step s (sub.trans (Finset.erase_subset _ _)))
      have added := Gauge.Small.add (.of_forall fun _ => zero_le_one) single
        (tail.restrict inf_le_left)
      exact added.congr (.of_forall fun i => sub_add_sub_cancel _ _ _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
      simp only [sub_self]
      exact Gauge.small_zero

theorem exchange_limit (nd : w.Nodup) {S : Finset κ}
    (diff : ∀ᶠ i in f, Set.InjOn (σ i) (S : Set κ)) (hr : ∀ᶠ i in f, 0 ≤ r i)
    (step : ∀ s ⊆ S, ∀ j ∈ s, Stage P f r Ω A G w σ s j)
    (lim : Tendsto r f (nhds 0)) (k : ℕ) :
    Tendsto (fun i => P.p k (run A G S w Ω i - run A G ∅ w Ω i)) f (nhds 0) :=
  (exchange nd diff hr step).limit lim k

#print axioms LocalCharge.Stage
#print axioms LocalCharge.exchange
#print axioms LocalCharge.exchange_limit
end LocalCharge
