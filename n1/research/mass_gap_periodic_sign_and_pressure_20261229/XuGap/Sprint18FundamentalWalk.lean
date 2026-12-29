import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Group

/-!
Rooted tests for complete physical read lists, with one gauge per site.
Parallel edges are different keys. Visiting an edge twice uses its original
value twice. A reverse visit uses the inverse, with no new fit or new label.
-/

namespace XuGap.Sprint18

variable {V : Type*} {E : V → V → Type*} {G : Type*} [Group G]
variable {r x y z : V}

/-- A parenthesized word with typed endpoints and both orientations. -/
inductive Walk (E : V → V → Type*) : V → V → Type _ where
  | nil (x : V) : Walk E x x
  | edge {x y : V} (e : E x y) : Walk E x y
  | rev {x y : V} (p : Walk E x y) : Walk E y x
  | join {x y z : V} (p : Walk E x y) (q : Walk E y z) : Walk E x z

abbrev Field (E : V → V → Type*) (G : Type*) := ∀ ⦃x y⦄, E x y → G

def word (A : Field E G) : {x y : V} → Walk E x y → G
  | _, _, .nil _ => 1
  | _, _, .edge e => A e
  | _, _, .rev p => (word A p)⁻¹
  | _, _, .join p q => word A p * word A q

def gauge (h : V → G) (A : Field E G) : Field E G :=
  fun ⦃x y⦄ e => h x * A e * (h y)⁻¹

theorem word_gauge (A : Field E G) (h : V → G) (w : Walk E x y) :
    word (gauge h A) w = h x * word A w * (h y)⁻¹ := by
  induction w with
  | nil => simp [word]
  | edge => rfl
  | rev _ ih => rw [word, ih, word]; group
  | join _ _ ip iq => rw [word, ip, iq, word]; group

/-- Any one route per vertex suffices. A spanning tree minimizes the tests. -/
structure Routes (E : V → V → Type*) (r : V) where
  path : ∀ x, Walk E r x
  base : path r = .nil r

variable (T : Routes E r) (A P : Field E G) (k : G)

def loopAt (e : E x y) : Walk E r r :=
  .join (.join (T.path x) (.edge e)) (.rev (T.path y))

def based (T : Routes E r) (A : Field E G) : Field E G :=
  fun ⦃_ _⦄ e => word A (loopAt T e)

/-- The only candidate with prescribed value k at the root. -/
def align (x : V) := (word P (T.path x))⁻¹ * k * word A (T.path x)

theorem align_base : align T A P k r = k := by
  simp [align, T.base, word]

theorem align_unique (h : V → G) (hr : h r = k) (hP : P = gauge h A) :
    align T A P k = h := by
  funext v
  rw [align, hP, word_gauge, hr]
  group

theorem based_eq_gauge : based T A = gauge (fun v => word A (T.path v)) A := by
  rfl

/-- A forward tree edge needs no test. The reverse case follows by inversion. -/
theorem tree_trivial (e : E x y) (ht : T.path y = .join (T.path x) (.edge e)) :
    based T A e = 1 := by
  simp only [based, loopAt, ht, word]
  group

theorem tree_trivial_rev (e : E x y)
    (ht : T.path x = .join (T.path y) (.rev (.edge e))) :
    based T A e = 1 := by
  simp only [based, loopAt, ht, word]
  group

/-- Simultaneous rooted conjugacy, including all parallel keys and loops. -/
theorem based_iff :
    (∀ {u v} (e : E u v), based T P e = k * based T A e * k⁻¹) ↔
    (∃ h : V → G, h r = k ∧ P = gauge h A) := by
  constructor
  · intro he
    refine ⟨align T A P k, align_base T A P k, ?_⟩
    funext u v e
    have h := he e
    simp only [based, loopAt, word] at h
    calc
      P e = (word P (T.path u))⁻¹ *
          (word P (T.path u) * P e * (word P (T.path v))⁻¹) * word P (T.path v) := by group
      _ = _ := by rw [h]; unfold gauge align; group
  · rintro ⟨h, hr, rfl⟩ u v e
    unfold based
    rw [word_gauge, hr]

theorem closed_iff :
    (∀ w : Walk E r r, word P w = k * word A w * k⁻¹) ↔
    (∀ {u v} (e : E u v), based T P e = k * based T A e * k⁻¹) := by
  constructor
  · exact fun h {_ _} e => h (loopAt T e)
  · intro he
    obtain ⟨h, hr, rfl⟩ := (based_iff T A P k).mp he
    intro w
    rw [word_gauge, hr]

/-- Includes arbitrary chronological and repeated reads of the framed input.
Other data supplied to the program must be common on the entire record. -/
theorem simultaneous_program {Y : Type*} (run : Field E G → Y)
    (he : ∀ {u v} (e : E u v), based T P e = k * based T A e * k⁻¹)
    (g : V → G) :
    run (gauge (fun v => g v * (align T A P k v)⁻¹) P) = run (gauge g A) := by
  obtain ⟨h, hr, hp⟩ := (based_iff T A P k).mp he
  rw [align_unique T A P k h hr hp, hp]
  apply congrArg run
  funext u v e
  unfold gauge
  group

/-- Unitary chord distances and distances pulled back by representations
are allowed. In particular the distance may fail to detect a central sign. -/
structure Chord (G : Type*) [Group G] where
  d : G → G → ℝ
  self : ∀ a, d a a = 0
  inv : ∀ a b, d a⁻¹ b⁻¹ = d a b
  shift : ∀ a b u v, d (u * a * v) (u * b * v) = d a b
  triangle : ∀ a b c, d a c ≤ d a b + d b c

def toll (c : Field E ℝ) : {x y : V} → Walk E x y → ℝ
  | _, _, .nil _ => 0
  | _, _, .edge e => c e
  | _, _, .rev p => toll c p
  | _, _, .join p q => toll c p + toll c q

variable (D : Chord G)

theorem product_bound (a b c d : G) :
    D.d (a * c) (b * d) ≤ D.d a b + D.d c d := by
  apply (D.triangle _ (b * c) _).trans
  exact le_of_eq (congrArg₂ (· + ·) (by simpa using D.shift a b 1 c)
    (by simpa using D.shift c d b 1))

def defect : Field E ℝ :=
  fun ⦃_ _⦄ e => D.d (based T P e) (k * based T A e * k⁻¹)

/-- In the reconstructed frames the actual local error equals the based
closed-word defect. There is no path-length factor from the tree. -/
theorem edge_defect (e : E x y) :
    D.d (P e) (gauge (align T A P k) A e) = defect T A P k D e := by
  rw [← D.shift _ _ (word P (T.path x)) (word P (T.path y))⁻¹]
  unfold defect based loopAt
  simp only [word]
  congr 1
  unfold gauge align
  group

/-- Pay each visited non-tree edge with multiplicity, in its actual order. -/
theorem walk_bound (w : Walk E x y) :
    D.d (word P w) (align T A P k x * word A w * (align T A P k y)⁻¹) ≤
      toll (defect T A P k D) w := by
  rw [← word_gauge]
  induction w with
  | nil => simp [word, toll, D.self]
  | edge e => exact (edge_defect T A P k D e).le
  | rev p ih => simpa only [word, toll, D.inv] using ih
  | join p q hp hq =>
    simp only [word, toll]
    exact (product_bound D _ _ _ _).trans (add_le_add hp hq)

theorem tree_cost_zero (e : E x y) (ht : T.path y = .join (T.path x) (.edge e)) :
    defect T A P k D e = 0 := by
  simp [defect, tree_trivial T A e ht, tree_trivial T P e ht, D.self]

theorem tree_cost_zero_rev (e : E x y)
    (ht : T.path x = .join (T.path y) (.rev (.edge e))) :
    defect T A P k D e = 0 := by
  simp [defect, tree_trivial_rev T A e ht, tree_trivial_rev T P e ht, D.self]

/-- Two loops at one root. Each test separately admits a conjugator.
The mixed word distinguishes the records, even with free root gauge. -/
theorem separate_conjugators_fail (a b : G) (hab : b * a ≠ a * b) :
    let U : Bool → G := fun _ => a
    let W : Bool → G := fun i => if i then b * a * b⁻¹ else a
    (∀ i, ∃ k : G, W i = k * U i * k⁻¹) ∧
    (¬ ∃ k : G, ∀ i, W i = k * U i * k⁻¹) ∧
    U true * (U false)⁻¹ = 1 ∧ W true * (W false)⁻¹ ≠ 1 := by
  have h : b * a * b⁻¹ ≠ a := by
    intro he
    apply hab
    calc
      b * a = b * a * b⁻¹ * b := by group
      _ = a * b := by rw [he]
  dsimp
  refine ⟨?_, ?_, mul_inv_cancel a, ?_⟩
  · intro i
    cases i
    · exact ⟨1, by simp⟩
    · exact ⟨b, rfl⟩
  · rintro ⟨k, hk⟩
    exact h ((hk true).trans (hk false).symm)
  · intro he
    exact h (mul_inv_eq_one.mp he)

end XuGap.Sprint18

#print axioms XuGap.Sprint18.word_gauge
#print axioms XuGap.Sprint18.align_base
#print axioms XuGap.Sprint18.align_unique
#print axioms XuGap.Sprint18.based_eq_gauge
#print axioms XuGap.Sprint18.tree_trivial
#print axioms XuGap.Sprint18.based_iff
#print axioms XuGap.Sprint18.closed_iff
#print axioms XuGap.Sprint18.simultaneous_program
#print axioms XuGap.Sprint18.product_bound
#print axioms XuGap.Sprint18.edge_defect
#print axioms XuGap.Sprint18.walk_bound
#print axioms XuGap.Sprint18.tree_cost_zero
#print axioms XuGap.Sprint18.tree_trivial_rev
#print axioms XuGap.Sprint18.tree_cost_zero_rev
#print axioms XuGap.Sprint18.separate_conjugators_fail
