import ChargeLimit.TimeStencil

/-! Countably many extractions, with one common subsequence.
The tail relation preserves every scalar limit, including an
uncountable family of limits already obtained at one stage. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.VacuumSign
variable {i j u v : ℕ → ℕ}

def Retains (u v : ℕ → ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ᶠ k in atTop, P (u k)) → ∀ᶠ k in atTop, P (v k)

lemma Retains.limit {X : Type*} {l : Filter X} (h : Retains u v)
    (F : ℕ → X) (a : Tendsto (fun k => F (u k)) atTop l) :
    Tendsto (fun k => F (v k)) atTop l :=
  fun S hS => h (fun k => F k ∈ S) (a hS)

abbrev Run := {u : ℕ → ℕ // StrictMono u}

theorem diagonal_runs (G : ℕ → (ℕ → ℕ) → Prop)
    (available : ∀ n (u : Run), ∃ v : Run, G n (u.val ∘ v.val))
    (keep : ∀ n u v, Retains u v → G n u → G n v) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ n, G n τ := by
  choose step hs using available
  let rows : ℕ → Run :=
    Nat.rec ⟨id,strictMono_id⟩
      (fun n u => ⟨u.val ∘ (step n u).val,u.property.comp (step n u).property⟩)
  have next_row (n k : ℕ) :
      (rows (n+1)).val k = (rows n).val ((step n (rows n)).val k) := rfl
  let τ (n : ℕ) := (rows n).val n
  have hτ : StrictMono τ := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact (rows n).property ((Nat.lt_succ_self n).trans_le
      ((step n (rows n)).property.id_le (n+1)))
  have lift (m n k : ℕ) (hm : m ≤ n) :
      ∃ l, k ≤ l ∧ (rows n).val k = (rows m).val l := by
    induction n, hm using Nat.le_induction generalizing k with
    | base => exact ⟨k,le_rfl,rfl⟩
    | succ n _ ih =>
      obtain ⟨l,hl,he⟩ := ih ((step n (rows n)).val k)
      exact ⟨l,((step n (rows n)).property.id_le k).trans hl,(next_row n k).trans he⟩
  have hr (m : ℕ) : Retains (rows m).val τ := by
    intro P hp
    obtain ⟨N,hN⟩ := eventually_atTop.1 hp
    filter_upwards [eventually_ge_atTop m,eventually_ge_atTop N] with k hk hn
    obtain ⟨l,hl,he⟩ := lift m k k hk
    change P ((rows k).val k)
    rw [he]
    exact hN l (hn.trans hl)
  exact ⟨τ,hτ,fun n => keep n (rows (n+1)).val τ (hr (n+1)) (hs n (rows n))⟩

end ChargeLimit.VacuumSign
