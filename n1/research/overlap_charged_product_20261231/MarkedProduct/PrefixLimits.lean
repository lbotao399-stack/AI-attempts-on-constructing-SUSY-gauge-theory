import MarkedProduct.Endpoints
import MarkedProduct.Tiers

/-! Use the same finite declarations at fixed q, then pass to a limit. No limit of an individual oscillating increment is needed here. -/

noncomputable section

open Filter Topology Set Function

namespace MarkedProduct

def PriceSet (r : Rates) (q : ℕ) : Set ℝ :=
  {u | ∃ v β N, Inputs r v β q N ∧ first v q = u}

variable {r : Rates} {q : ℕ} {u : ℝ}

theorem closed_price (z : u ∈ closure (PriceSet r q)) :
    r.floor * (len q)^r.low ≤ |u| ∧ |u| ≤ r.ceiling * (len q)^r.high := by
  have p : PriceSet r q ⊆
      {x | |x| ∈ Set.Icc (r.floor * (len q)^r.low) (r.ceiling * (len q)^r.high)} := by
    rintro _ ⟨v,β,N,t,rfl⟩
    exact original_product t
  exact closure_minimal p (isClosed_Icc.preimage continuous_abs) z

theorem prefix_limit {ι : Type*} {F : Filter ι} [F.NeBot]
    {v β : ι → ℕ → ℝ} {N : ι → ℕ}
    (t : ∀ᶠ i in F, Inputs r (v i) (β i) q (N i))
    (p : Tendsto (fun i => first (v i) q) F (𝓝 u)) :
    u ∈ closure (PriceSet r q) :=
  mem_closure_of_tendsto p (t.mono fun i h => ⟨v i, β i, N i, h, rfl⟩)

theorem two_limits {v β : ℕ → ℕ → ℕ → ℝ} {y : ℕ → ℝ}
    (t : ∀ᶠ i in atTop, ∀ᶠ N in atTop, Inputs r (v i N) (β i N) q N)
    (p : ∀ᶠ i in atTop, Tendsto (fun N => first (v i N) q) atTop (𝓝 (y i)))
    (s : Tendsto y atTop (𝓝 u)) :
    u ∈ closure (PriceSet r q) := by
  apply isClosed_closure.mem_of_tendsto s
  exact (t.and p).mono fun i h => prefix_limit h.1 h.2

theorem finite_factors {ι : Type*} {F : Filter ι}
    {v : ι → ℕ → ℝ} {a : ℕ → ℝ}
    (p : ∀ j < q, Tendsto (fun i => v i j) F (𝓝 (a j))) :
    Tendsto (fun i => first (v i) q) F (𝓝 (first a q)) := by
  unfold first
  exact tendsto_finset_prod _ fun j hj => p j (Finset.mem_range.mp hj)

end MarkedProduct

#print axioms MarkedProduct.closed_price
#print axioms MarkedProduct.prefix_limit
#print axioms MarkedProduct.two_limits
#print axioms MarkedProduct.finite_factors
