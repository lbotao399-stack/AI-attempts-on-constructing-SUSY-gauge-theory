import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Abel

/-!
Physical incoming CAR in the unphased X convention of Occupied Words (1).
The lists in `word` are in operator order. Only the argument of `probe`
is stored backwards, so cons adds the rightmost test next to the ket.
This representation keeps the grade sign of right exterior multiplication.
-/
namespace XuGap.Sprint28

variable {K V E S : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E]
variable (X : V →ₗ[K] (E →ₗ[K] E))

/-- The scalar pairing is a row against a *fixed* creator, linear in the row. -/
def Mixed (D : (E →ₗ[K] E)) (φ : V →ₗ[K] K) : Prop :=
  ∀ x v, X x (D v) = φ x • v - D (X x v)

def word (b : S → V) : List S → (E →ₗ[K] E)
  | [] => LinearMap.id
  | x :: l => (X (b x)).comp (word b l)

theorem word_append (b : S → V) (l r : List S) (v : E) :
    word X b (l ++ r) v = word X b l (word X b r v) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.cons_append, word, LinearMap.comp_apply, ih]

/-- The first term retains the head. The second deletes it and crosses
exactly the tail, so the sign at position r (one-based) is (-1)^(m-r). -/
def hits (φ : V →ₗ[K] K) (b : S → V) : List S → E → E
  | [], _ => 0
  | x :: l, v => X (b x) (hits φ b l v) +
      (-1 : K)^l.length • (φ (b x) • word X b l v)

theorem incoming (D : (E →ₗ[K] E)) (φ : V →ₗ[K] K) (car : Mixed X D φ)
    (b : S → V) (l : List S) (v : E) :
    word X b l (D v) =
      hits X φ b l v + (-1 : K)^l.length • D (word X b l v) := by
  induction l with
  | nil => simp [word, hits]
  | cons x l ih =>
    simp only [word, LinearMap.comp_apply, ih, map_add, map_smul, car (b x),
      hits, List.length_cons, pow_succ, mul_smul, neg_smul, one_smul, smul_sub, smul_neg]
    abel

/-- For a self-contact, both orders give precisely the shorter word in sum.
No division by the vacuum, and the bare two-slot field phase is not included. -/
theorem both_orders (D : (E →ₗ[K] E)) (φ : V →ₗ[K] K) (car : Mixed X D φ)
    (b : S → V) (l : List S) (u : V) (v : E) :
    word X b l (X u (D v)) + word X b l (D (X u v)) = φ u • word X b l v := by
  rw [car u, map_sub, map_smul, sub_add_cancel]

variable (β : E →ₗ[K] K)

/-- Pull a coefficient back along the actual retained rows. -/
def probe (b : S → V) (v : E) (o : List S) : K := β (word X b o.reverse v)

theorem probe_cons (b : S → V) (v : E) (x : S) (o : List S) :
    probe X β b v (x :: o) = probe X β b (X (b x) v) o := by
  simp only [probe, List.reverse_cons, word_append, word, LinearMap.comp_apply,
    LinearMap.id_apply]

/-- Right exterior multiplication on tests given in reverse order.
The coefficient of the last test is positive. -/
def rightWedge (p : S → K) : List S → (List S → K) → K
  | [], _ => 0
  | x :: l, f => p x * f l - rightWedge p l (fun t => f (x :: t))

/-- Chain (4) at coefficient level, including odd intermediate kets. -/
theorem push_creator (D : (E →ₗ[K] E)) (φ : V →ₗ[K] K) (car : Mixed X D φ)
    (vac : ∀ w, β (D w) = 0) (b : S → V) (v : E) (o : List S) :
    probe X β b (D v) o = rightWedge (φ ∘ b) o (probe X β b v) := by
  induction o generalizing v with
  | nil => exact vac v
  | cons x l ih =>
    rw [probe_cons, car (b x), rightWedge]
    have h : ∀ a w, probe X β b (a • v - w) l =
        a * probe X β b v l - probe X β b w l := by
      intro a w
      simp only [probe, map_sub, map_smul, smul_eq_mul]
    rw [h, ih]
    simp only [Function.comp_apply, probe_cons]

/-- The physical left insertion X† X after the entire marked list.
All external hits precede blocking. Only the survivor pays a column. -/
theorem mixed_transport {T : Type*} (D : (E →ₗ[K] E)) (φ : V →ₗ[K] K)
    (car : Mixed X D φ) (vac : ∀ w, β (D w) = 0)
    (a : T → V) (I : List T) (b : S → V) (o : List S) (k : V) (v : E) :
    probe X β b (word X a I (D (X k v))) o =
      probe X β b (hits X φ a I (X k v)) o +
      (-1 : K)^I.length * rightWedge (φ ∘ b) o (probe X β b (word X a I (X k v))) := by
  rw [incoming X D φ car, ← push_creator X β D φ car vac]
  simp only [probe, map_add, map_smul, smul_eq_mul]

end XuGap.Sprint28

#print axioms XuGap.Sprint28.Mixed
#print axioms XuGap.Sprint28.word
#print axioms XuGap.Sprint28.word_append
#print axioms XuGap.Sprint28.hits
#print axioms XuGap.Sprint28.incoming
#print axioms XuGap.Sprint28.both_orders
#print axioms XuGap.Sprint28.probe
#print axioms XuGap.Sprint28.probe_cons
#print axioms XuGap.Sprint28.rightWedge
#print axioms XuGap.Sprint28.push_creator
#print axioms XuGap.Sprint28.mixed_transport
