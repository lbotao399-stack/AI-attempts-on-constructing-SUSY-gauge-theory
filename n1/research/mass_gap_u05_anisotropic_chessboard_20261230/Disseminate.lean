import StripBound.Rules

/-! Cyclic shifts and reflection at the central interface. -/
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
theorem rotate_stack (p : Rules A h d θ L) (r : Width h d ℓ H) (hd : 0 < δ)
    (s : ∀ j, Slab A d δ μ 0 ℓ (f j)) (e : x.length + y.length = 2*H) :
    L (stack μ ℓ d f (x ++ y)) = L (stack μ ℓ d f (y ++ x)) := by
  have safe₁ := stack_safe (x := x ++ y) r hd.le s (by rwa [List.length_append])
  have safe₂ := stack_safe (x := y ++ x) r hd.le s (by rwa [List.length_append,add_comm])
  obtain ⟨k,hk⟩ := r.moves x.length
  have ht : (x.length:ℝ)+y.length = 2*H := by exact_mod_cast e
  have he : h*k+d + -(d/2) = -(d/2)+y.length*ℓ := by
    rw [hk,r.side,← ht]
    ring
  have z : h*k+(-(d/2)+x.length*ℓ) = -(d/2) := by rw [hk]; ring
  unfold stack at safe₁ safe₂ ⊢
  rw [place_join] at safe₁ safe₂
  rw [place_join,place_join,p.turn hd μ k _ _ safe₁]
  · rw [slide_place,slide_place,z,he]
  · rw [slide_place,slide_place,z,he]
    exact safe₂

theorem fold_stack (p : Rules A h d θ L) (r : Width h d ℓ H) (hd : 0 < δ)
    (s : ∀ j, Slab A d δ μ 0 ℓ (f j)) (sj : ∀ j, f (J j) = reflected θ μ ℓ (f j))
    (hx : x.length = H) (hy : y.length = H) :
    L (stack μ ℓ d f (x ++ y)) ^ 2 ≤
      L (stack μ ℓ d f (x ++ mirror J x)) * L (stack μ ℓ d f (mirror J y ++ y)) := by
  have tx : -(d/2)+x.length*ℓ = 0 := by rw [hx,r.side]; ring
  have ty : (y.length:ℝ)*ℓ = d/2 := by rw [hy,r.side]; ring
  have tm : -(d/2)+(mirror J y).length*ℓ = 0 := by rw [mirror_size,ty,neg_add_cancel]
  have a := place_slab (x := x) (fun j _ => s j) r.pos.le hd.le (-(d/2))
  have b := place_slab (x := y) (fun j _ => s j) r.pos.le hd.le 0
  rw [tx] at a
  rw [zero_add,ty] at b
  have e := p.fold hd μ _ _ a b
  rw [reflect_place sj,reflect_place sj,tx,ty,neg_zero,zero_add] at e
  simpa only [stack,place_join,tx,tm] using e

theorem axis_product [Finite α] (p : Rules A h d θ L) (r : Width h d ℓ H) (hd : 0 < δ)
    (s : ∀ j, Slab A d δ μ 0 ℓ (f j)) (sj : ∀ j, f (J j) = reflected θ μ ℓ (f j))
    {β : Type*} {T : α → β} (t : ∀ j, T (J j) = T j)
    {C : β → ℝ} (c : ∀ a, 0 < C a) (b : ∀ a w, w.map T = List.replicate (2*H) a →
      L (stack μ ℓ d f w) ≤ C a ^ (2*H))
    (hx : x.length = 2*H) : L (stack μ ℓ d f x) ≤ bill T C x := by
  have circ : Circle H J (fun w => L (stack μ ℓ d f w)) :=
    ⟨fun _ _ => p.pos _, fun _ _ => rotate_stack p r hd s, fun _ _ => fold_stack p r hd s sj⟩
  exact circ.product t r.steps c b hx

#print axioms StripBound.rotate_stack
#print axioms StripBound.fold_stack
#print axioms StripBound.axis_product

end StripBound
end
