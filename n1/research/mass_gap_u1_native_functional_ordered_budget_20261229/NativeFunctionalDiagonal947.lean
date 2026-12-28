import Mathlib.Topology.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Monotone.Basic
namespace XuGap.NativeFunctionalDiagonal947
noncomputable section
open Filter
open scoped Topology

/-- A strictly increasing natural subsequence never sends a
cutoff index backwards. -/
theorem mono_id (σ:ℕ→ℕ) (hσ:StrictMono σ):∀n,n≤σ n := by
  intro n
  induction n with
  | zero=>omega
  | succ n ih=>exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hσ (Nat.lt_succ_self n)))

/-- The nested selections in the original common trajectory
retain each earlier subsequence and its lower index. -/
theorem nested_index (σ τ:ℕ→ℕ→ℕ)
    (hτ:∀j,StrictMono (τ j))
    (hnest:∀j n,σ (j+1) n=σ j (τ j n)):
    ∀k m,k≤m→∀n,∃i,n≤i ∧ σ m n=σ k i := by
  intro k m h
  induction h with
  | refl=>intro n;exact ⟨n,le_rfl,rfl⟩
  | @step m h ih=>
    intro n
    obtain ⟨i,hi,hei⟩:=ih (τ m n)
    exact ⟨i,(mono_id (τ m) (hτ m) n).trans hi,(hnest m n).trans hei⟩

theorem diagonal_strict (σ τ:ℕ→ℕ→ℕ)
    (hσ:∀j,StrictMono (σ j)) (hτ:∀j,StrictMono (τ j))
    (hnest:∀j n,σ (j+1) n=σ j (τ j n)):
    StrictMono (fun n=>σ n n) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [hnest n (n+1)]
  exact hσ n (lt_of_lt_of_le (Nat.lt_succ_self n) (mono_id (τ n) (hτ n) (n+1)))

/-- A diagonal subsequence keeps convergence of every fixed
dense test along its own admitted nested cutoff sequence. -/
theorem diagonal_test {E:Type*} [TopologicalSpace E]
    (σ τ:ℕ→ℕ→ℕ) (hτ:∀j,StrictMono (τ j))
    (hnest:∀j n,σ (j+1) n=σ j (τ j n))
    (F:ℕ→E) (v:E) (k:ℕ)
    (hF:Tendsto (fun n=>F (σ k n)) atTop (𝓝 v)):
    Tendsto (fun n=>F (σ n n)) atTop (𝓝 v) := by
  rw [Filter.tendsto_def] at hF ⊢
  intro s hs
  obtain ⟨N,hN⟩:=eventually_atTop.1 (hF s hs)
  apply eventually_atTop.2
  refine ⟨max N k,?_⟩
  intro n hn
  have hk:k≤n:=le_trans (le_max_right _ _) hn
  obtain ⟨i,hi,he⟩:=nested_index σ τ hτ hnest k n hk n
  change F (σ n n) ∈ s
  rw [he]
  exact hN i ((le_trans (le_max_left _ _) hn).trans hi)

end
end XuGap.NativeFunctionalDiagonal947
#print axioms XuGap.NativeFunctionalDiagonal947.mono_id
#print axioms XuGap.NativeFunctionalDiagonal947.nested_index
#print axioms XuGap.NativeFunctionalDiagonal947.diagonal_strict
#print axioms XuGap.NativeFunctionalDiagonal947.diagonal_test

