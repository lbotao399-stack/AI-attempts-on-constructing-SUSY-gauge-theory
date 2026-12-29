import XuGap.Sprint28MovingColumn

/-!
Retained §1 and Joint Variation (1) keep the microscopic list BEFORE
the output list. This file works in that literal order. In particular,
the right wedge of the pushed creator must not be inserted as a left
wedge with the same sign in every degree.
-/
namespace XuGap.Sprint28

variable {K V E J S T : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E]
variable (X : V →ₗ[K] (E →ₗ[K] E))
    (anti : ∀ x y v, X x (X y v) = -X y (X x v))

include anti in
theorem pass_slot (b : S → V) (o : List S) (k : V) (v : E) :
    word X b o (X k v) = (-1 : K)^o.length • X k (word X b o v) := by
  induction o with
  | nil => simp [word]
  | cons x l ih =>
    simp only [word, LinearMap.comp_apply, ih, map_smul, List.length_cons, pow_succ,
      mul_smul, neg_smul, one_smul]
    rw [anti (b x) k]

include anti in
/-- The correction from the blocked-ket convention to the retained reading. -/
theorem swap_blocks (a : T → V) (I : List T) (b : S → V) (o : List S) (v : E) :
    word X a I (word X b o v) =
      (-1 : K)^(o.length * I.length) • word X b o (word X a I v) := by
  induction I with
  | nil => simp [word]
  | cons x l ih =>
    simp only [word, LinearMap.comp_apply, ih, map_smul, List.length_cons, Nat.mul_succ,
      pow_add, mul_smul]
    rw [pass_slot X anti b o (a x), ← mul_smul ((-1 : K)^o.length), ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_smul]

include anti in
/-- Removal of a matched slot and re-insertion of the surviving X at that
position have identical signs. Together they produce the ordered row variation. -/
theorem hits_as_rows (φ : V →ₗ[K] K) (b : S → V) (o : List S) (k : V) (v : E) :
    hits X φ b o (X k v) = vary X b (fun x => φ (b x) • k) o v := by
  induction o with
  | nil => rfl
  | cons x l ih =>
    rw [hits, ih, pass_slot X anti, vary, map_smul, LinearMap.smul_apply, add_comm,
      smul_comm ((-1 : K)^l.length) (φ (b x)), ← mul_smul ((-1 : K)^l.length), ← mul_pow, neg_one_mul,
      neg_neg, one_pow, one_smul]

variable (β : E →ₗ[K] K)

include anti in
/-- The two terms are the external hits and the column wedge, respectively.
The input adjoint is immediately to the left of X k, with no internal hit. -/
theorem marked_mixed (D : E →ₗ[K] E) (φ : V →ₗ[K] K) (car : Mixed X D φ)
    (vac : ∀ w, β (D w) = 0) (a : T → V) (I : List T) (b : S → V) (o : List S)
    (k : V) (v : E) :
    β (word X a I (word X b o (D (X k v)))) =
      β (hits X φ a I (X k (word X b o v))) +
      β (word X a I (vary X b (fun x => φ (b x) • k) o v)) := by
  rw [incoming X D φ car b, hits_as_rows X anti, pass_slot X anti, map_smul, ← mul_smul,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, map_add, incoming X D φ car a]
  simp only [map_add, map_smul, vac, smul_zero, add_zero, zero_add, add_comm]

variable (s : Finset J) (D : J → E →ₗ[K] E) (φ : J → V →ₗ[K] K) (k : J → V)
    (car : ∀ j ∈ s, Mixed X (D j) (φ j)) (vac : ∀ j ∈ s, ∀ w, β (D j w) = 0)

include anti car vac in
/-- Exact common-history variation in retained order. The same s,D,φ,k
act on the ket, the marked slots and the column. r and w are left intact. -/
theorem retained_variation (a : T → V) (I : List T) (b r : S → V) (o : List S) (v w : E) :
    β (word X a I (word X b o (generator X s D k v + w))) +
        β (word X a I (vary X b (fun x => r x - drift s φ k (b x)) o v)) =
      β (vary X a (drift s φ k ∘ a) I (word X b o v)) +
        β (word X a I (vary X b r o v)) +
        β (word X a I (word X b o w)) := by
  have cancel : vary X b r o v = vary X b (drift s φ k ∘ b) o v +
      vary X b (fun x => r x - drift s φ k (b x)) o v := by
    rw [← vary_add]
    simp only [Function.comp_apply, add_sub_cancel]
  rw [cancel]
  simp only [map_add, generator_word X s D φ k anti car, generator_bra X s D k β vac]
  abel

include anti car vac in
theorem retained_fixed (a : T → V) (I : List T) (b : S → V) (o : List S) (v : E)
    (fixed : ∀ i ∈ I, drift s φ k (a i) = 0) :
    β (word X a I (word X b o (generator X s D k v))) +
        β (word X a I (vary X b (fun x => -drift s φ k (b x)) o v)) = 0 := by
  have h := retained_variation X anti β s D φ k car vac a I b (fun _ => 0) o v 0
  rw [vary_fixed X a (drift s φ k ∘ a) I _ fixed,
      vary_fixed X b _ o _ (fun _ _ => rfl)] at h
  simpa using h

end XuGap.Sprint28

#print axioms XuGap.Sprint28.pass_slot
#print axioms XuGap.Sprint28.swap_blocks
#print axioms XuGap.Sprint28.hits_as_rows
#print axioms XuGap.Sprint28.marked_mixed
#print axioms XuGap.Sprint28.retained_variation
#print axioms XuGap.Sprint28.retained_fixed
