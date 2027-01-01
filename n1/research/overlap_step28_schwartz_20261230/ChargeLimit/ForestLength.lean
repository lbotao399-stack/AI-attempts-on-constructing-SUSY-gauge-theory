import ChargeLimit.ForestUnique

/-! Invariant lengths and the two local rectangles used in the relative estimate. -/
noncomputable section
open Paper
namespace ChargeLimit.Forest
open Whitney (Bit root node lo hi lo_self hi_self lo_ne hi_ne)
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {b d : Bit}

variable {G : Type} [Group G]
variable {U V : Links (N*2) G} {t s : Paper.Lattice (N*2) → G}

variable {L : G → ℝ}

structure Length (L : G → ℝ) : Prop where
  nonneg : ∀ g, 0 ≤ L g
  unit : L 1 = 0
  inv : ∀ g, L g⁻¹ = L g
  mul : ∀ g h, L (g*h) ≤ L g + L h
  conj : ∀ g h, L (h*g*h⁻¹) = L g

lemma Length.swap (h : Length L) (a b : G) : L (b*a⁻¹) = L (a*b⁻¹) := by
  rw [← h.inv (b*a⁻¹),mul_inv_rev,inv_inv]

lemma Length.step (h : Length L) (a b r : G) :
    L (b*r⁻¹) ≤ L (a*r⁻¹) + L (a*b⁻¹) := by
  have he := h.mul (b*a⁻¹) (a*r⁻¹)
  rwa [mul_assoc,inv_mul_cancel_left,h.swap a b,add_comm] at he

lemma ordered {y : Lattice N} {U : Links N G} (i j : Fin 4)
    (h : U (y,j) = 1) (k : U (y+unitStep i,j) = 1) :
    U (y,i) * (U (y+unitStep j,i))⁻¹ = loop U y i j := by
  rw [loop,h,k,one_mul,mul_one]

theorem rectangle {y : Lattice N} {U : Links N G} (i j : Fin 4)
    (h : U (y,j) = 1) (k : U (y+unitStep i+unitStep i,j) = 1) :
    pair U y i * (pair U (y+unitStep j) i)⁻¹ =
      U (y,i) * loop U (y+unitStep i) i j * (U (y,i))⁻¹ * loop U y i j := by
  unfold pair loop
  rw [h,k,add_right_comm y (unitStep j) (unitStep i)]
  group

lemma Length.rectangle_le (h : Length L) {y : Lattice N} {U : Links N G} (i j : Fin 4)
    (l : U (y,j) = 1) (k : U (y+unitStep i+unitStep i,j) = 1) :
    L (pair U y i * (pair U (y+unitStep j) i)⁻¹) ≤
      L (loop U (y+unitStep i) i j) + L (loop U y i j) := by
  rw [rectangle i j l k]
  exact (h.mul _ _).trans_eq (by rw [h.conj])

theorem Length.invariant (h : Length L) (t : Lattice N → G) (U : Links N G)
    (y : Lattice N) (i j : Fin 4) :
    L (loop (gauge t U) y i j) = L (loop U y i j) := by
  rw [loop_gauge,h.conj]

end ChargeLimit.Forest
