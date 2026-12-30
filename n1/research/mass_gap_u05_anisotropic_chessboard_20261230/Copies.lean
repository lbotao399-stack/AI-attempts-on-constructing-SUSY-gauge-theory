import StripBound.Disseminate

/-! Each strip keeps its own label and its own bound under dissemination. -/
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
def orient (θ : Fin 4 → Label → Label) (μ : Fin 4) (ℓ : ℝ) (w : Word)
    (s : Bool) : Word := if s then reflected θ μ ℓ w else w

theorem Slab.orient (s : Slab A d δ μ 0 ℓ w) (p : Rules A h d θ L) (z : Bool) :
    Slab A d δ μ 0 ℓ (StripBound.orient θ μ ℓ w z) := by
  unfold StripBound.orient
  split
  · exact s.mate (p.closed μ)
  · exact s

theorem place_map {β : Type*} (f : β → Word) (g : α → β) (x : List α) (t ℓ : ℝ)
    (μ : Fin 4) : place μ ℓ f t (x.map g) = place μ ℓ (f ∘ g) t x := by
  induction x generalizing t with
  | nil => rfl
  | cons a u ih => rw [List.map_cons,place,ih,place]; rfl

theorem place_on (f g : α → Word) {x : List α} (e : ∀ a ∈ x, f a = g a)
    (μ : Fin 4) (ℓ t : ℝ) : place μ ℓ f t x = place μ ℓ g t x := by
  induction x generalizing t with
  | nil => rfl
  | cons a u ih =>
    rw [place,place,e a List.mem_cons_self,ih (fun j hj => e _ (List.mem_cons_of_mem _ hj))]

def Copies (θ : Fin 4 → Label → Label) (μ : Fin 4) (ℓ d : ℝ)
    (H : ℕ) (L : Word → ℝ) (w : Word) (C : ℝ) :=
  ∀ x : List Bool, x.length = 2*H → L (stack μ ℓ d (orient θ μ ℓ w) x) ≤ C ^ (2*H)

theorem strips [Finite α] (p : Rules A h d θ L) (r : Width h d ℓ H) (hd : 0 < δ)
    (s : ∀ j, Slab A d δ μ 0 ℓ (f j)) {C : α → ℝ} (c : ∀ j, 0 < C j)
    (b : ∀ j, Copies θ μ ℓ d H L (f j) (C j)) (hx : x.length = 2*H) :
    L (stack μ ℓ d f x) ≤ (x.map C).prod := by
  let g : α × Bool → Word := fun a => orient θ μ ℓ (f a.1) a.2
  let J : α × Bool → α × Bool := fun a => (a.1,!a.2)
  have s' (j) : Slab A d δ μ 0 ℓ (g j) := (s j.1).orient p _
  have e (j) : g (J j) = reflected θ μ ℓ (g j) := by
    rcases j with ⟨a,b⟩
    have h₀ := reflected_twice (w := f a)
      (fun q hq => p.twice μ q.1 ((s a).labels q hq)) ℓ
    cases b <;> simp [g,J,orient,h₀]
  let y := x.map (fun j => (j,false))
  have hy : y.length = 2*H := by simp [y,hx]
  have z := axis_product p r hd s' e (T := Prod.fst) (fun _ => rfl) c
    (by
      intro a u hu
      have he : ∀ j ∈ u, g j = (orient θ μ ℓ (f a) ∘ Prod.snd) j := by
        intro j hj
        have h' : j.1 ∈ List.replicate (2*H) a := hu ▸ List.mem_map_of_mem hj
        simp only [g,(List.mem_replicate.mp h').2,Function.comp_apply]
      rw [stack,place_on _ _ he,← place_map]
      apply b a
      simpa using congrArg List.length hu) hy
  simpa [stack,y,place_map,bill,Function.comp_def,g,orient] using z

#print axioms StripBound.orient
#print axioms StripBound.Slab.orient
#print axioms StripBound.place_map
#print axioms StripBound.place_on
#print axioms StripBound.Copies
#print axioms StripBound.strips

end StripBound
end
