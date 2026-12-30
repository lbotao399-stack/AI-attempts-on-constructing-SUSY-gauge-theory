import StripBound.Copies

/-! An isolated strip can be tested by filling just its axis. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
variable {tr : Trajectory} {D : Notes tr} {i : ℕ}
variable {A : Finset Label} {d δ a b c t ℓ : ℝ} {μ ν : Fin 4} {u v w : Word}
variable {α : Type*} {f : α → Word} {x y z : List α} {H : ℕ}
variable {J : α → α} {θ : Fin 4 → Label → Label}
variable {h : ℝ} {L : Word → ℝ} {m : ℕ}
theorem place_empty (he : ∀ j ∈ x, f j = []) (μ : Fin 4) (ℓ t : ℝ) :
    place μ ℓ f t x = [] := by
  induction x generalizing t with
  | nil => rfl
  | cons a u ih =>
    rw [place,he a List.mem_cons_self,ih (fun j hj => he _ (List.mem_cons_of_mem _ hj))]
    rfl

theorem Copies.empty (p : L [] ≤ 1) (θ : Fin 4 → Label → Label) (μ : Fin 4)
    (ℓ d : ℝ) (H : ℕ) : Copies θ μ ℓ d H L [] 1 := by
  intro x _
  rw [stack,place_empty (by intro j _;cases j <;> rfl),one_pow]
  exact p

theorem empty_place (hf : f j = []) (k : ℕ) (μ : Fin 4) (ℓ t : ℝ) :
    place μ ℓ f t (List.replicate k j) = [] := by
  apply place_empty
  exact fun x hx => by rwa [(List.mem_replicate.mp hx).2]

theorem single_strip (p : Rules A h d θ L) (r : Width h d ℓ H) (hd : 0 < δ)
    (s : Slab A d δ μ 0 ℓ w) {C : ℝ} (c : 0 < C)
    (b : Copies θ μ ℓ d H L w C) : L w ≤ C := by
  let g (x : Bool) := if x then w else []
  let B (x : Bool) := if x then C else 1
  let t := List.replicate H false ++ true :: List.replicate (H-1) false
  have e : t.length = 2*H := by
    simp only [t,List.length_append,List.length_replicate,List.length_cons]
    have := r.steps
    omega
  have h₁ (j : Bool) : Slab A d δ μ 0 ℓ (g j) := by
    cases j
    · exact Slab.nil _ _ _ _ _ _
    · exact s
  have h₂ (j : Bool) : 0 < B j := by cases j <;> simp [B,c]
  have h₃ (j : Bool) : Copies θ μ ℓ d H L (g j) (B j) := by
    cases j
    · exact Copies.empty p.empty _ _ _ _ _
    · exact b
  have z := strips p r hd h₁ h₂ h₃ e
  have he : g false = [] := rfl
  have ht : -(d/2)+H*ℓ = 0 := by rw [r.side]; ring
  unfold t stack at z
  rw [place_join, empty_place he, List.length_replicate, ht, place, slide_zero, empty_place he] at z
  simpa [B,g,List.map_replicate,List.prod_replicate] using z

#print axioms StripBound.place_empty
#print axioms StripBound.Copies.empty
#print axioms StripBound.empty_place
#print axioms StripBound.single_strip

end StripBound
end
