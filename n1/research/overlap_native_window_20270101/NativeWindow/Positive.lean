import NativeWindow.Labels

/-! All sizes of reflected matrices at the same period. Projection is applied to the rows before the two sums, including entries with a zero label. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
namespace NativeWindow

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}

def PositiveAt (D : Notes tr) (d i : ℕ) :=
  ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (n : ℕ) (w : Fin n → BoundsSplit.Word),
    (∀ s, ∀ p ∈ w s, p.1 ∈ Label.dim d) →
    (∀ s, (∀ p ∈ w s, p.1 ∈ D.G) ∧ Inside tr i δ (w s) ∧
      (∀ p ∈ w s, ∀ x ∈ tsupport p.2, δ ≤ x μ) ∧ (w s).Pairwise (Sep δ)) →
    ∀ (c : Fin n → ℂ) (η : ℝ), 0 < η → ∀ᶠ N in atTop, ∃ t : ℝ, 0 ≤ t ∧
      ‖∑ s, ∑ s', star (c s) * c s' * wordO D.R D.z i N (reflW D.θ μ (w s) ++ w s') - t‖ ≤ η

theorem reflected (a : Respect D) (m : ℕ → ℕ) (i N : ℕ)
    (μ : Fin 4) (w u : BoundsSplit.Word) :
    wordO (notes D m).R (notes D m).z i N (reflW (notes D m).θ μ w ++ u) =
    wordO D.R D.z i N (reflW D.θ μ (cut (m i) w) ++ cut (m i) u) := by
  change wordO (truncate D.R m) (scalar m D.z) i N (reflW D.θ μ w ++ u) = _
  rw [cut_ordered,cut_append,cut_refl a]

theorem positive (e : Respect D) (a : ∀ᶠ i in atTop, PositiveAt D (m i) i) :
    ReflectionPositiveO (notes D m) := by
  filter_upwards [a] with i p
  intro μ δ h n w u c η g
  have b (s : Fin n) := u s
  have t := p μ δ h n (fun s => cut (m i) (w s)) (fun _ _ h => cut_dim _ h)
  have y := t (fun s => ⟨cut_labels e (b s).1 _, cut_inside (b s).2.1 _,
    fun q h => by
      obtain ⟨v,r,rfl⟩ := List.mem_map.mp h
      exact (b s).2.2.1 v r,
    cut_sep (b s).2.2.2 _⟩) c η g
  filter_upwards [y] with N j
  simp only [reflected e]
  exact j

end NativeWindow

#print axioms NativeWindow.reflected
#print axioms NativeWindow.positive
