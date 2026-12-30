import OrderedMass.Weights

/-! A periodwise bound on one coefficient becomes a tail bound with leading constant one. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap Filter Topology
variable {tr : Trajectory} {i j n : ℕ} {ε σ : ℝ} {γ : List (Fin 4)} {l : List Factor}
variable {F : Correction} {V W : Label}

def allowed (F : Correction) (i N : ℕ) : Prop :=
  ∀ n, ∀ V ∈ Label.dim n, ∀ γ,
    F i N V γ ∈ polyDim (n - 2 * γ.length)

def size (F : Correction) (i N : ℕ) (V : Label) (γ : List (Fin 4))
    (l : List Factor) : ℝ := ‖coeff l (F i N V γ)‖

structure LocalBounds (tr : Trajectory) (F : Correction) : Prop where
  dimension : ∀ i, ∀ᶠ N in atTop, allowed F i N
  bound : ∀ i n, ∀ V ∈ Label.dim n, ∀ γ l, ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, ∀ᶠ N in atTop, size F i N V γ l ≤ c * cost tr n γ l ε N

theorem LocalBounds.unit (h : LocalBounds tr F) (i : ℕ) (hV : V ∈ Label.dim n)
    (γ : List (Fin 4)) (l : List Factor) (he : 0 < ε) :
    ∀ᶠ N in atTop, size F i N V γ l ≤ cost tr n γ l ε N := by
  obtain ⟨c, hc⟩ := h.bound i n V hV γ l (ε/2) (by positivity)
  filter_upwards [hc, absorb (tr := tr) (n := n) (γ := γ) (l := l) he c] with N hN hk
  exact hN.trans hk

theorem finite_control (x w : ℕ → ℝ) (hw : ∀ N, 0 < w N)
    (h : ∀ᶠ N in atTop, x N ≤ w N) :
    ∃ c : ℝ, ∀ N, x N ≤ c * w N := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 h
  obtain ⟨b,hb⟩ := ((Set.finite_Iio K).image (fun N => x N / w N)).bddAbove
  refine ⟨max 1 b, fun N => ?_⟩
  rcases lt_or_ge N K with hn | hn
  · apply (div_le_iff₀ (hw N)).mp
    exact (hb (Set.mem_image_of_mem _ hn)).trans (le_max_right _ _)
  · exact (hK N hn).trans (le_mul_of_one_le_left (hw N).le (le_max_left _ _))

theorem LocalBounds.finite (h : LocalBounds tr F) (i : ℕ) (hV : V ∈ Label.dim n)
    (γ : List (Fin 4)) (l : List Factor) (he : 0 < ε) :
    ∃ c : ℝ, ∀ N, size F i N V γ l ≤ c * cost tr n γ l ε N :=
  finite_control _ _ cost_pos (h.unit i hV γ l he)

#print axioms OrderedMass.allowed
#print axioms OrderedMass.size
#print axioms OrderedMass.LocalBounds
#print axioms OrderedMass.LocalBounds.unit
#print axioms OrderedMass.finite_control
#print axioms OrderedMass.LocalBounds.finite

end OrderedMass
end
