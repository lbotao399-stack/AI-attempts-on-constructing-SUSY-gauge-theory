import XuGap.Sprint28IncomingCAR

/-!
A complete mixed generator on incoming X slots, with the physical
moving-row contribution. All formulae are first-order identities over
a fixed history. No limit or differentiability of a selector is used.
-/
namespace XuGap.Sprint28

variable {K V E J S T : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E]
variable (X : V →ₗ[K] (E →ₗ[K] E))

/-- One summand for each row of the incoming X† X matrix. -/
def generator (s : Finset J) (D : J → E →ₗ[K] E) (k : J → V) : E →ₗ[K] E :=
  ∑ j ∈ s, (D j).comp (X (k j))

/-- The induced action on rows. For coordinate pairings it is x ↦ x A. -/
def drift (s : Finset J) (φ : J → V →ₗ[K] K) (k : J → V) (x : V) : V :=
  ∑ j ∈ s, φ j x • k j

/-- Exact first coefficient of an ordered product of X(b + t·db). -/
def vary (b db : S → V) : List S → E → E
  | [], _ => 0
  | x :: l, v => X (db x) (word X b l v) + X (b x) (vary b db l v)

theorem vary_add (b c d : S → V) (l : List S) (v : E) :
    vary X b (fun x => c x + d x) l v = vary X b c l v + vary X b d l v := by
  induction l with
  | nil => simp [vary]
  | cons x l ih =>
    simp only [vary, ih, map_add, LinearMap.add_apply]
    abel

theorem vary_fixed (b d : S → V) (l : List S) (v : E) (h : ∀ x ∈ l, d x = 0) :
    vary X b d l v = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [vary, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp

variable (s : Finset J) (D : J → E →ₗ[K] E) (φ : J → V →ₗ[K] K) (k : J → V)
    (anti : ∀ x y v, X x (X y v) = -X y (X x v))
    (car : ∀ j ∈ s, Mixed X (D j) (φ j))
    (β : E →ₗ[K] K) (vac : ∀ j ∈ s, ∀ w, β (D j w) = 0)

theorem sum_at (f : J → E →ₗ[K] E) (v : E) :
    (∑ j ∈ s, f j) v = ∑ j ∈ s, f j v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => simp only [Finset.sum_insert hj, LinearMap.add_apply, ih]

include anti car in
/-- The minus from moving through the adjoint cancels the X-X swap.
The remaining summand is exactly the contact against this row. -/
theorem generator_contact (x : V) (v : E) :
    X x (generator X s D k v) =
      generator X s D k (X x v) + X (drift s φ k x) v := by
  simp only [generator, drift, sum_at, LinearMap.comp_apply, map_sum,
    map_smul, LinearMap.smul_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [car j hj x, anti x, map_neg, sub_neg_eq_add, add_comm]

include vac in
theorem generator_bra (v : E) : β (generator X s D k v) = 0 := by
  simp only [generator, sum_at, LinearMap.comp_apply, map_sum]
  exact Finset.sum_eq_zero (fun j hj => vac j hj _)

include anti car in
theorem generator_word (b : S → V) (l : List S) (v : E) :
    word X b l (generator X s D k v) =
      generator X s D k (word X b l v) + vary X b (drift s φ k ∘ b) l v := by
  induction l with
  | nil => exact (add_zero _).symm
  | cons x l ih =>
    simp only [word, LinearMap.comp_apply, ih, map_add, vary, Function.comp_apply]
    rw [generator_contact X s D φ k anti car, add_assoc]

include anti car vac in
/-- Both output terms cancel before taking a norm. Here r is the retained
root action plus any genuine column residual. The incoming w is the
unremoved ket derivative. I and o are both in operator order. -/
theorem ket_plus_column (a : T → V) (I : List T) (b r : S → V) (o : List S) (v w : E) :
    β (word X b o (word X a I (generator X s D k v + w))) +
        β (vary X b (fun x => r x - drift s φ k (b x)) o (word X a I v)) =
      β (word X b o (vary X a (drift s φ k ∘ a) I v)) +
        β (vary X b r o (word X a I v)) +
        β (word X b o (word X a I w)) := by
  have cancel : vary X b r o (word X a I v) =
      vary X b (drift s φ k ∘ b) o (word X a I v) +
        vary X b (fun x => r x - drift s φ k (b x)) o (word X a I v) := by
    rw [← vary_add]
    simp only [Function.comp_apply, add_sub_cancel]
  rw [map_add, generator_word X s D φ k anti car, map_add, map_add, map_add,
    generator_word X s D φ k anti car, cancel]
  simp only [map_add, generator_bra X s D k β vac]
  abel

include anti car vac in
/-- Complete star with fixed measured slots and fixed output roots. -/
theorem complete_star (a : T → V) (I : List T) (b : S → V) (o : List S) (v : E)
    (fixed : ∀ i ∈ I, drift s φ k (a i) = 0) :
    β (word X b o (word X a I (generator X s D k v))) +
        β (vary X b (fun x => -drift s φ k (b x)) o (word X a I v)) = 0 := by
  have h := ket_plus_column X s D φ k anti car β vac a I b (fun _ => 0) o v 0
  rw [vary_fixed X a (drift s φ k ∘ a) I v fixed, vary_fixed X b _ o _ (fun _ _ => rfl)] at h
  simpa using h

end XuGap.Sprint28

#print axioms XuGap.Sprint28.generator
#print axioms XuGap.Sprint28.drift
#print axioms XuGap.Sprint28.vary
#print axioms XuGap.Sprint28.vary_add
#print axioms XuGap.Sprint28.vary_fixed
#print axioms XuGap.Sprint28.sum_at
#print axioms XuGap.Sprint28.generator_contact
#print axioms XuGap.Sprint28.generator_bra
#print axioms XuGap.Sprint28.generator_word
#print axioms XuGap.Sprint28.ket_plus_column
#print axioms XuGap.Sprint28.complete_star
