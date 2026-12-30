import Std

/-!
Coverage in a single disjoint packing. α ranges over the selected
labels only. D is the set of actual flags in an intact input, or the
listed flags in a separated term. No new test of an omitted link.
-/
namespace FlagHalo

variable {V α : Type}

structure Packing (D : V → Prop) (near : V → V → Prop) (α : Type) where
  hit : α → V → Prop
  assigned : α → V → Prop
  cover : ∀ x, D x ↔ ∃ a, assigned a x
  inside : ∀ {a x}, assigned a x → hit a x
  halo : ∀ {a x y}, assigned a x → near x y → hit a y
  disjoint : ∀ {a b x}, hit a x → hit b x → a = b

variable {D : V → Prop} {near : V → V → Prop}

/-- Reachability staying inside a set, with the initial vertex included. -/
inductive Chain (D : V → Prop) (near : V → V → Prop) (x : V) : V → Prop where
  | start : D x → Chain D near x x
  | extend {y z} : Chain D near x y → near y z → D z → Chain D near x z

theorem endpoint {x y : V} (c : Chain D near x y) : D y := by
  cases c with
  | start h => exact h
  | extend _ _ h => exact h

theorem mono {D' : V → Prop} (h : ∀ z, D z → D' z)
    {x y : V} (c : Chain D near x y) : Chain D' near x y := by
  induction c with
  | start hx => exact .start (h _ hx)
  | extend _ edge hz ih => exact .extend ih edge (h _ hz)

variable (P : Packing D near α)

/-- The local assignment is uniquely determined on a selected support. -/
theorem exactOn (a : α) (x : V) : P.assigned a x ↔ D x ∧ P.hit a x := by
  constructor
  · intro h
    exact ⟨(P.cover x).mpr ⟨a, h⟩, P.inside h⟩
  · rintro ⟨hx, ha⟩
    obtain ⟨b, hb⟩ := (P.cover x).mp hx
    exact (P.disjoint (P.inside hb) ha) ▸ hb

theorem oneOwner {a : α} {x y : V} (hx : P.assigned a x) (c : Chain D near x y) :
    P.assigned a y := by
  induction c with
  | start _ => exact hx
  | extend _ edge hz ih => exact (exactOn P a _).mpr ⟨hz, P.halo ih edge⟩

/-- A hard cluster computed from its owning label is exactly the global one. -/
theorem localCluster {a : α} {x : V} (hx : P.assigned a x) (y : V) :
    Chain D near x y ↔ Chain (P.assigned a) near x y := by
  constructor
  · intro c
    induction c with
    | start _ => exact .start hx
    | extend prev edge hz ih => exact .extend ih edge (oneOwner P hx (.extend prev edge hz))
  · exact mono fun z h => ((exactOn P a z).mp h).1

/-- Ownership persists if the active set uses a stricter local test. -/
theorem refined {E : V → Prop} (sub : ∀ x, E x → D x) {a : α} {x : V}
    (hx : P.assigned a x) (y : V) :
    Chain E near x y ↔ Chain (fun z => E z ∧ P.assigned a z) near x y := by
  constructor
  · intro c
    induction c with
    | start he => exact .start ⟨he, hx⟩
    | extend prev edge hz ih =>
      exact .extend ih edge ⟨hz, oneOwner P hx (mono sub (.extend prev edge hz))⟩
  · exact mono fun _ h => h.1

/-- Every queried neighborhood belongs to the same selected support.
No charge per evaluation of a stored decision is required. -/
theorem allReads {a : α} {x y z : V}
    (hx : P.assigned a x) (c : Chain D near x y) (read : near y z) :
    P.hit a z := P.halo (oneOwner P hx c) read

/-- Grouping whole selected components can only enlarge the protected halo. -/
def merge {β : Type} (f : α → β) : Packing D near β where
  hit b x := ∃ a, f a = b ∧ P.hit a x
  assigned b x := ∃ a, f a = b ∧ P.assigned a x
  cover x := by
    rw [P.cover]
    exact ⟨fun ⟨a,h⟩ => ⟨f a,a,rfl,h⟩,fun ⟨_,a,_,h⟩ => ⟨a,h⟩⟩
  inside := by
    rintro _ _ ⟨a,rfl,h⟩
    exact ⟨a,rfl,P.inside h⟩
  halo := by
    rintro _ _ _ ⟨a,rfl,h⟩ e
    exact ⟨a,rfl,P.halo h e⟩
  disjoint := by
    rintro _ _ _ ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
    exact congrArg f (P.disjoint ha hb)

/-- In a sign-normalized net the change of root sign multiplies
both endpoint frames by the same sign. -/
theorem frameChange (root u v left edge right : Bool) :
    (((root ^^ u) ^^ left) ^^ ((u ^^ edge) ^^ v)) ^^ ((root ^^ v) ^^ right)
       = (left ^^ edge) ^^ right := by
  cases root <;> cases u <;> cases v <;> cases left <;> cases edge <;> cases right <;> rfl

end FlagHalo
