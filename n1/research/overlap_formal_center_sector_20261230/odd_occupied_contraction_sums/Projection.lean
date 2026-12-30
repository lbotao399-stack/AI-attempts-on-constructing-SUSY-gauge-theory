import Std

/-!
Ordered contractions of A/occupied_determinant (6) and (7). Maps act
on the left and need not commute. The input consists of additive maps
and the two range and solve identities on intact data. In particular
the argument does not require a physical plus inverse.

Use F for fine spin-color columns and U for the rectangular target.
For the ordered products, E acts on an incoming argument and R on the
other side of the kernel. In the Hilbert space application R is the
adjoint of E. Taking R = E uses self-adjointness separately.
-/

namespace OddProjection

class Vectors (X : Type) extends Add X, Sub X, Zero X where
  commute (x y : X) : x + y = y + x
  regroup (x y z : X) : (x + y) + z = x + (y + z)
  addZero (x : X) : x + 0 = x
  takeBack (x y : X) : x + y - y = x
  restore (x y : X) : x - y + y = x

open Vectors

variable {F U : Type} [Vectors F] [Vectors U]

theorem zero_add (x : F) : 0 + x = x := by rw [commute, addZero]

theorem sub_zero (x : F) : x - 0 = x := by
  have h := takeBack x 0
  rwa [addZero] at h

theorem sub_self (x : F) : x - x = 0 := by
  have h := takeBack 0 x
  rwa [zero_add] at h

theorem sub_vanishes (x y : F) : x - y = 0 ↔ y = x := by
  constructor
  · intro h
    have h' := restore x y
    rwa [h, zero_add] at h'
  · intro h
    rw [h, sub_self]

structure Linear (X Y : Type) [Vectors X] [Vectors Y] where
  apply : X → Y
  plus : ∀ x y, apply (x + y) = apply x + apply y

instance : CoeFun (Linear F U) (fun _ => F → U) := ⟨Linear.apply⟩

theorem map_zero (A : Linear F U) : A 0 = 0 := by
  have h := A.plus 0 0
  rw [addZero] at h
  have h' := takeBack (A 0) (A 0)
  rw [← h, sub_self] at h'
  exact h'.symm

theorem map_sub (A : Linear F U) (x y : F) : A (x - y) = A x - A y := by
  have h := A.plus (x - y) y
  rw [restore] at h
  exact (takeBack (A (x - y)) (A y)).symm.trans (congrArg (fun z => z - A y) h.symm)

/-- The two original orders use M and its complement, respectively.
The output is the column to be paired with the removal test. -/
def first (M : F → F) (R E : Linear F F) (x : F) := R (M (x - E x))

def reverseOrder (M : F → F) (R E : Linear F F) (x : F) :=
  R ((x - E x) - M (x - E x))

/-- The CAR defect is R (I - E), regardless of the internal kernel. -/
theorem order_sum (M : F → F) (R E : Linear F F) (x : F) :
    first M R E x + reverseOrder M R E x = R x - R (E x) := by
  unfold first reverseOrder
  rw [← R.plus, commute, restore, map_sub]

/-- For a self-adjoint incoming map, vanishing of this defect as a
column for every argument is equivalent to idempotence. -/
theorem defect_iff (M : F → F) (E : Linear F F) :
    (∀ x, first M E E x + reverseOrder M E E x = 0) ↔
    ∀ x, E (E x) = E x := by
  constructor
  · intro h x
    exact (sub_vanishes (E x) (E (E x))).mp ((order_sum M E E x).symm.trans (h x))
  · intro h x
    exact (order_sum M E E x).trans ((sub_vanishes _ _).mpr (h x))

theorem order_flip (M : F → F) (E : Linear F F) (h : ∀ x, E (E x) = E x) (x : F) :
    reverseOrder M E E x = 0 - first M E E x := by
  have h' := (defect_iff M E).mpr h x
  rw [← h', commute, takeBack]

/-- An arbitrary graph generator G yields C = (I - P) C P whenever
C = (I - P) G P and P is a projection. -/
theorem graph_support (P C G : Linear F F) (pp : ∀ x, P (P x) = P x)
    (cg : ∀ x, C x = G (P x) - P (G (P x))) (x : F) :
    C x = C (P x) - P (C (P x)) := by
  rw [cg x, cg (P x), pp, map_sub P, pp, sub_self, sub_zero]

/-- A restricted inverse row K satisfies P K = K and K A_F B u = u
on the range of P. The incoming projection E above may differ from P. -/
structure Pair (F U : Type) [Vectors F] [Vectors U] where
  P : Linear F F
  C : Linear F F
  K : Linear U F
  AF : Linear F U
  pp : ∀ x, P (P x) = P x
  graph : ∀ x, C x = C (P x) - P (C (P x))
  rangeK : ∀ z, P (K z) = K z
  solve : ∀ x, P x = x → K (AF (x + C x)) = x

variable (r : Pair F U)

def B (x : F) := x + r.C x
def unB (x : F) := x - r.C x
def M (x : F) := B r (r.K (r.AF x))
def D (x : F) := first (M r) r.P r.P x

theorem pc (x : F) : r.P (r.C x) = 0 := by
  rw [r.graph x, map_sub, r.pp, sub_self]

theorem cp (x : F) : r.C (r.P x) = r.C x := by
  have h := r.graph x
  rw [pc, sub_zero] at h
  exact h.symm

theorem square_zero (x : F) : r.C (r.C x) = 0 := by
  rw [← cp r (r.C x), pc, map_zero]

theorem inverse_left (x : F) : unB r (B r x) = x := by
  unfold B unB
  rw [r.C.plus, square_zero, addZero, takeBack]

theorem inverse_right (x : F) : B r (unB r x) = x := by
  unfold B unB
  rw [map_sub, square_zero, sub_zero, restore]

theorem projection_row (x : F) : r.P (M r x) = r.K (r.AF x) := by
  unfold M B
  rw [r.P.plus, pc, addZero, r.rangeK]

theorem on_graph (x : F) (hx : r.P x = x) : M r (B r x) = B r x := by
  unfold M
  rw [show r.K (r.AF (B r x)) = x from r.solve x hx]

theorem idempotent (x : F) : M r (M r x) = M r x :=
  on_graph r (r.K (r.AF x)) (r.rangeK _)

/-- The range of M is precisely the graph B applied to the occupied band. -/
theorem range_iff (x : F) :
    (∃ y, M r y = x) ↔ ∃ u, r.P u = u ∧ B r u = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, r.rangeK (r.AF y), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, on_graph r u hu⟩

theorem ordered_block (x : F) : D r x = r.K (r.AF (x - r.P x)) := by
  exact projection_row r (x - r.P x)

theorem reverse_block (x : F) : reverseOrder (M r) r.P r.P x = 0 - D r x :=
  order_flip (M r) r.P r.pp x

theorem pd (x : F) : r.P (D r x) = D r x := by
  rw [ordered_block, r.rangeK]

theorem dp (x : F) : D r (r.P x) = 0 := by
  rw [ordered_block, r.pp, sub_self, map_zero, map_zero]

theorem d_square_zero (x : F) : D r (D r x) = 0 := by
  rw [← pd r x, dp]

theorem kernel_iff (x : F) : M r x = 0 ↔ r.K (r.AF x) = 0 := by
  constructor
  · intro hx
    rw [← projection_row, hx, map_zero]
  · intro hx
    unfold M B
    rw [hx, map_zero, addZero]

theorem complement_idempotent (x : F) :
    (x - M r x) - M r (x - M r x) = x - M r x := by
  have h : M r (x - M r x) = 0 := by
    apply (kernel_iff r _).mpr
    rw [map_sub, map_sub, ← projection_row r (M r x), idempotent,
      projection_row, sub_self]
  rw [h, sub_zero]

theorem split_input (x : F) : B r x = (x - r.P x) + B r (r.P x) := by
  unfold B
  rw [cp, ← regroup, restore]

/-- Exact triangularization for a nonzero graph. No adjoint of M or
commutation between P and M has been used. -/
theorem conjugate (x : F) : unB r (M r (B r x)) = D r x + r.P x := by
  unfold M
  rw [inverse_left, split_input, r.AF.plus, r.K.plus,
    show r.K (r.AF (B r (r.P x))) = r.P x from r.solve _ (r.pp x),
    ordered_block]

/-- P M (I - P) = (I - C) M (I + C) - P. -/
theorem graph_block (x : F) : D r x = unB r (M r (B r x)) - r.P x := by
  rw [conjugate, takeBack]

theorem reconstruct (x : F) : M r x = B r (D r (unB r x) + r.P x) := by
  have h := conjugate r (unB r x)
  rw [inverse_right, show r.P (unB r x) = r.P x by
    unfold unB
    rw [map_sub, pc, sub_zero]] at h
  rw [← h, inverse_right]

/-- At zero graph with the same incoming projection the creation-first
block is M - P, with the order-reversed block P - M. -/
theorem zero_graph (h : ∀ x, r.C x = 0) (x : F) :
    first (M r) r.P r.P x = M r x - r.P x ∧
    reverseOrder (M r) r.P r.P x = r.P x - M r x := by
  have hf : D r x = M r x - r.P x := by
    rw [graph_block, show B r x = x by rw [B, h, addZero], unB, h, sub_zero]
  refine ⟨hf, ?_⟩
  rw [reverse_block, hf]
  have hsum : r.P x - M r x + (M r x - r.P x) = 0 := by
    have eq := takeBack (r.P x - M r x + (M r x - r.P x)) (r.P x)
    rw [regroup, restore, restore, sub_self] at eq
    exact eq.symm
  rw [← hsum, takeBack]

theorem block_right (x : F) : M r (x - r.P x) = B r (D r x) := by
  rw [ordered_block]
  rfl

theorem block_left (x : F) : M r x - r.P (M r x) = r.C (M r x) := by
  rw [projection_row]
  unfold M B
  rw [r.C.plus, square_zero, addZero, commute, takeBack]

theorem diagonal (x : F) : r.P (M r (r.P x)) = r.P x - D r (r.C x) := by
  have h := r.solve (r.P x) (r.pp x)
  rw [cp, r.AF.plus, r.K.plus] at h
  rw [projection_row, ordered_block, pc, sub_zero]
  have he := takeBack (r.K (r.AF (r.P x))) (r.K (r.AF (r.C x)))
  rw [h] at he
  exact he.symm

/-- The simpler same-band formula holds on all input columns precisely
when the graph is zero. -/
theorem zero_graph_iff :
    (∀ x, first (M r) r.P r.P x = M r x - r.P x) ↔ ∀ x, r.C x = 0 := by
  constructor
  · intro h x
    have hh : D r (B r (r.P x)) = M r (B r (r.P x)) - r.P (B r (r.P x)) := h _
    rw [on_graph r _ (r.pp x)] at hh
    have hb : r.P (B r (r.P x)) = r.P x := by
      rw [B, r.P.plus, r.pp, pc, addZero]
    rw [hb, show B r (r.P x) - r.P x = r.C x by
      rw [B, cp, commute, takeBack]] at hh
    have hd := pd r (B r (r.P x))
    rw [hh, pc] at hd
    exact hd.symm
  · intro h x
    exact (zero_graph r h x).1

end OddProjection
