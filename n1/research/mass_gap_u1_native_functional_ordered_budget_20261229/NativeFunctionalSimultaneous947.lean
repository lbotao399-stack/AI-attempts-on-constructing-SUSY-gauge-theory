import XuGap.NativeFunctionalDiagonal947
namespace XuGap.NativeFunctionalDiagonal947
noncomputable section
open Filter
open scoped Topology

/-- A compactness supplier on every restricted trajectory is
enough to select all countably many actual tests simultaneously.
No independent sequence of A/P bare parameters is created. -/
theorem simultaneous_tests {E:Type*} [TopologicalSpace E]
    (F:ℕ→ℕ→E)
    (hsub:∀k (σ:ℕ→ℕ),StrictMono σ→
      ∃τ:ℕ→ℕ,StrictMono τ ∧ ∃v:E,Tendsto (fun n=>F k (σ (τ n))) atTop (𝓝 v)):
    ∃δ:ℕ→ℕ,StrictMono δ ∧ ∀k,∃v:E,Tendsto (fun n=>F k (δ n)) atTop (𝓝 v) := by
  classical
  let S:=( {σ:ℕ→ℕ//StrictMono σ} )
  let next:ℕ→S→S:=fun k σ=>
    let τ:=Classical.choose (hsub k σ.1 σ.2)
    ⟨fun n=>σ.1 (τ n),σ.2.comp (Classical.choose_spec (hsub k σ.1 σ.2)).1⟩
  let seq:ℕ→S:=fun k=>Nat.rec ⟨id,strictMono_id⟩ (fun j σ=>next j σ) k
  let σ:ℕ→ℕ→ℕ:=fun k=>(seq k).1
  let τ:ℕ→ℕ→ℕ:=fun k=>Classical.choose (hsub k (seq k).1 (seq k).2)
  have hσ:∀k,StrictMono (σ k):=fun k=>(seq k).2
  have hτ:∀k,StrictMono (τ k):=fun k=>(Classical.choose_spec (hsub k (seq k).1 (seq k).2)).1
  have hnest:∀j n,σ (j+1) n=σ j (τ j n):=by
    intro j n
    rfl
  let δ:ℕ→ℕ:=fun n=>σ (n+1) (n+1)
  refine ⟨δ,?_ ,?_⟩
  · exact (diagonal_strict σ τ hσ hτ hnest).comp (strictMono_nat_of_lt_succ (fun n=>Nat.lt_succ_self (n+1)))
  · intro k
    obtain ⟨v,hv⟩:=(Classical.choose_spec (hsub k (seq k).1 (seq k).2)).2
    have hv':Tendsto (fun n=>F k (σ (k+1) n)) atTop (𝓝 v):=by
      simpa only [hnest] using hv
    refine ⟨v,?_⟩
    exact (diagonal_test σ τ hτ hnest (F k) v (k+1) hv').comp
      (strictMono_nat_of_lt_succ (fun n=>Nat.lt_succ_self (n+1))).tendsto_atTop

end
end XuGap.NativeFunctionalDiagonal947
#print axioms XuGap.NativeFunctionalDiagonal947.simultaneous_tests

