import ChargeLimit.TrackBack
import Mathlib.Order.Interval.Finset.Nat

/-! Exact threshold description of a countably generated
selection. Any cofinal outer sequence and sufficiently large
inner indices work, even without skipping outer indices. -/
noncomputable section
open Filter Set
open scoped Topology
namespace ChargeLimit.Coordinates
variable {p q : (ℕ → Stage) → Prop}

def Fine (b : ℕ → ℕ) (σ : ℕ → Stage) :=
  Tendsto (Prod.fst ∘ σ) atTop atTop ∧ ∀ᶠ k in atTop, b (σ k).1 ≤ (σ k).2

namespace Track

theorem threshold (h : Track p) : ∃ b : ℕ → ℕ, ∀ σ, Fine b σ → p σ := by
  obtain ⟨f,hf,hl,hp⟩ := h
  obtain ⟨U,hU⟩ := f.exists_antitone_basis
  have he (i : ℕ) : ∀ᶠ j in atTop, ∀ m ∈ Iic i,
      (∀ᶠ n in atTop, (i,n) ∈ U m) → (i,j) ∈ U m := by
    apply (eventually_all_finite (finite_Iic i)).mpr
    intro m _
    by_cases a : ∀ᶠ n in atTop, (i,n) ∈ U m
    · exact a.mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => False.elim (a h)
  choose b hb using fun i => eventually_atTop.mp (he i)
  refine ⟨b,fun σ hσ => hp σ ?_⟩
  intro s hs
  obtain ⟨m,hm⟩ := hU.mem_iff.mp hs
  have ha : ∀ᶠ i in atTop, ∀ᶠ j in atTop, (i,j) ∈ U m :=
    nested_iff.mp (hl (hU.mem m))
  apply mem_map.mpr
  filter_upwards [hσ.1.eventually ha,hσ.1.eventually (eventually_ge_atTop m),hσ.2]
    with k hk hn ho
  exact hm (hb _ _ ho m hn hk)

theorem threshold_iff :
    Track p ↔ ∃ b : ℕ → ℕ, ∀ σ, Fine b σ → p σ := by
  refine ⟨threshold,?_⟩
  rintro ⟨b,hb⟩
  have ht : Tendsto (Prod.fst : Stage → ℕ) nested atTop :=
    tendsto_fst.mono_left curry_le_prod
  have hv : ∀ᶠ s in nested, b s.1 ≤ s.2 :=
    nested_iff.mpr (Eventually.of_forall fun i => eventually_ge_atTop (b i))
  exact ((tendsto ht).both (eventual hv)).mono hb

end Track

theorem strict_choice (b : ℕ → ℕ) : ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ i, b i ≤ u i := by
  let u : ℕ → ℕ := Nat.rec (b 0) fun i k => max (k+1) (b (i+1))
  exact ⟨u,strictMono_nat_of_lt_succ fun _ => lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
    fun i => by cases i with
      | zero => exact le_rfl
      | succ n => exact le_max_right _ _⟩

theorem Track.all_periods (h : Track p) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ p (fun i => (i,u i)) := by
  obtain ⟨b,hb⟩ := h.threshold
  obtain ⟨u,hu,ht⟩ := strict_choice b
  exact ⟨u,hu,hb _ ⟨tendsto_id,Eventually.of_forall ht⟩⟩

end ChargeLimit.Coordinates
