import StripBound.Slab
import StripBound.Circle

/-! Concatenate the translated ordered words of a row. -/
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
def place (μ : Fin 4) (ℓ : ℝ) (f : α → Word) : ℝ → List α → Word
  | _, [] => []
  | t, j :: x => slide μ t (f j) ++ place μ ℓ f (t+ℓ) x

theorem place_join (μ : Fin 4) (ℓ : ℝ) (f : α → Word) (t : ℝ) (x y : List α) :
    place μ ℓ f t (x ++ y) =
      place μ ℓ f t x ++ place μ ℓ f (t + x.length * ℓ) y := by
  induction x generalizing t with
  | nil => simp [place]
  | cons j x ih =>
    simp only [List.cons_append,List.length_cons,place,ih,List.append_assoc,Nat.cast_add,
      Nat.cast_one]
    rw [show t+ℓ+x.length*ℓ = t+((x.length:ℝ)+1)*ℓ by ring]

theorem slide_place (μ : Fin 4) (ℓ : ℝ) (f : α → Word) (v t : ℝ) (x : List α) :
    slide μ v (place μ ℓ f t x) = place μ ℓ f (v+t) x := by
  induction x generalizing t with
  | nil => rfl
  | cons j x ih =>
    rw [place,slide_append,slide_twice,ih,place,add_assoc]

theorem place_single (μ : Fin 4) (ℓ : ℝ) (f : α → Word) (t : ℝ) (j : α) :
    place μ ℓ f t [j] = slide μ t (f j) := by simp [place]

theorem reflect_place (g : ∀ j, f (J j) = reflected θ μ ℓ (f j))
    (t : ℝ) (x : List α) :
    reflW θ μ (place μ ℓ f t x) =
      place μ ℓ f (-(t + x.length*ℓ)) (mirror J x) := by
  induction x generalizing t with
  | nil => rfl
  | cons j x ih =>
    have r (u v : Word) : reflW θ μ (u ++ v) = reflW θ μ v ++ reflW θ μ u := by
      simp only [reflW,List.map_append,List.reverse_append]
    have e : mirror J (j :: x) = mirror J x ++ [J j] := by simp [mirror]
    rw [place,r,ih,reflect_slide,e,place_join,place_single,g,reflected,slide_twice,mirror_size]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [show -(t+((x.length:ℝ)+1)*ℓ)+x.length*ℓ+ℓ = -t by ring,
      show t+((x.length:ℝ)+1)*ℓ=t+ℓ+x.length*ℓ by ring]

theorem place_slab (hs : ∀ j ∈ x, Slab A d δ μ 0 ℓ (f j))
    (hp : 0 ≤ ℓ) (hd : 0 ≤ δ) (t : ℝ) :
    Slab A d δ μ t (t+x.length*ℓ) (place μ ℓ f t x) := by
  induction x generalizing t with
  | nil => exact Slab.nil _ _ _ _ _ _
  | cons j x ih =>
    have a := (hs j List.mem_cons_self).slide_by t
    rw [zero_add,add_comm ℓ] at a
    have b := ih (fun k hk => hs k (List.mem_cons_of_mem _ hk)) (t+ℓ)
    have h := a.join b (by linarith) (by exact le_add_of_nonneg_right (by positivity)) hd
    simp only [List.length_cons,place,Nat.cast_add,Nat.cast_one]
    rw [show t+((x.length:ℝ)+1)*ℓ=t+ℓ+x.length*ℓ by ring]
    exact h

theorem place_other (h : ∀ j ∈ x, Band ν a b (f j)) (ne : ν ≠ μ) (ℓ t : ℝ) :
    Band ν a b (place μ ℓ f t x) := by
  induction x generalizing t with
  | nil => exact Band.nil _ _ _
  | cons j x ih =>
    exact ((h j List.mem_cons_self).slide_other ne t).join
      (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) (t+ℓ))

#print axioms StripBound.place
#print axioms StripBound.place_join
#print axioms StripBound.slide_place
#print axioms StripBound.place_single
#print axioms StripBound.reflect_place
#print axioms StripBound.place_slab
#print axioms StripBound.place_other

end StripBound
end
