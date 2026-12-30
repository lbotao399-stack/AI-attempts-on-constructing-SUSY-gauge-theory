import OrderedMass.Delay

/-! One simultaneous map with exactly the required growth and all fixed-period tails. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap Filter Topology
variable {tr : Trajectory} {i j n : ℕ} {ε σ : ℝ} {γ : List (Fin 4)} {l : List Factor}
variable {F : Correction} {V W : Label}
variable {T : ℕ → ℕ} {S : Renormalization tr}

theorem allowed_delay (h : LocalBounds tr F) (hT : ∀ i, cutoff h i ≤ T i)
    (S : Renormalization tr) (i N : ℕ) : allowed (delay T S F) i N := by
  by_cases hN : T i ≤ N
  · have h' := (beyond h i N ((hT i).trans hN)).2.1
    simpa only [allowed, delay, if_pos hN] using h'
  · simpa only [allowed, delay, if_neg hN] using S.ren_dim i N

theorem bound_delay (h : LocalBounds tr F) (hT : ∀ i, cutoff h i ≤ T i) (S : Renormalization tr)
    (hV : V ∈ Label.dim n) (γ : List (Fin 4)) (l : List Factor) (he : 0 < ε) :
    uniform tr (delay T S F) n V γ l ε :=
  uniform_span (fun _ hv => delay_basis h hT S hv γ l he) hV

def assemble (h : LocalBounds tr F) (hT : ∀ i, cutoff h i ≤ T i)
    (S : Renormalization tr) : Renormalization tr where
  ren := delay T S F
  ren_dim := allowed_delay h hT S
  ren_bound := fun _ _ hv γ l _ he => bound_delay h hT S hv γ l he

theorem same_tail (h : LocalBounds tr F) (hT : ∀ i, cutoff h i ≤ T i) (S : Renormalization tr)
    (i : ℕ) : ∀ᶠ N in atTop, (assemble h hT S).ren i N = F i N := by
  filter_upwards [eventually_ge_atTop (T i)] with N hN
  exact if_pos hN

theorem uniform_renormalization (h : LocalBounds tr F) (S : Renormalization tr)
    (D : ℕ → ℕ) :
    ∃ R : Renormalization tr, ∃ T : ℕ → ℕ, (∀ i, D i ≤ T i) ∧
      (∀ i N, R.ren i N = if T i ≤ N then F i N else S.ren i N) ∧
      ∀ i, ∀ᶠ N in atTop, R.ren i N = F i N := by
  let T i := max (cutoff h i) (D i)
  have hT : ∀ i, cutoff h i ≤ T i := fun i => le_max_left _ _
  exact ⟨assemble h hT S,T,fun _ => le_max_right _ _,fun _ _ => rfl,same_tail h hT S⟩

#print axioms OrderedMass.allowed_delay
#print axioms OrderedMass.bound_delay
#print axioms OrderedMass.assemble
#print axioms OrderedMass.same_tail
#print axioms OrderedMass.uniform_renormalization

end OrderedMass
end
