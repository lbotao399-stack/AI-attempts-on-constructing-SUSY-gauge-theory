import XuGap.Sprint13RawTerms
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Realization in the original source exterior algebra. Each output line
contains both spin slots. The sites, original colors, charge and spin slots
of extra coordinates are prescribed, with no distinctness test. -/

noncomputable section
open ComplexConjugate
namespace XuGap.Sprint13

abbrev Fine (S : Type) := S → Fin 3 → Bool → ℂ × ℂ
abbrev Words (S : Type) := ExteriorAlgebra ℂ (Fine S)
abbrev Choice (n : ℕ) := Fin n → Bool
abbrev Occupation (m : ℕ) := Fin m → Bool × Bool
abbrev Ket (m : ℕ) := EuclideanSpace ℂ (Occupation m)

structure Slot (S : Type) where
  site : S
  color : Fin 3
  charge : Bool
  second : Bool

/-- One original link configuration and its actual auxiliary draws.
F is the real adjoint clover, B includes the waves and seam signs.
The occupied functional is linear in the *ordered* centered word. -/
structure Original (S : Type) (n m : ℕ) where
  F : S → Fin 6 → Fin 3 → ℝ
  B : Fin m → S → Fin 3 → ℝ
  charge : Fin m → Bool
  fixed : Fin n → Slot S
  occupied : Words S →ₗ[ℂ] ℂ

namespace Original
variable {S : Type} {n m : ℕ} (o : Original S n m)

def conjugateRow (w : Fine S) : Fine S :=
  fun s a q => (-conj (w s a q).2, conj (w s a q).1)

def stencil (q : Bool) : Row S →ₗ[ℂ] Fine S where
  toFun u s a b := if b = q then ∑ p, (o.F s p a : ℂ) • u s p else 0
  map_add' u v := by
    funext s a b
    by_cases hb : b = q <;> simp [hb, smul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    funext s a b
    by_cases hb : b = q
    · simp only [hb, ↓reduceIte, RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    · simp [hb]

theorem partner_stencil (q : Bool) (u : Row S) :
    o.stencil q (K u) = conjugateRow (o.stencil q u) := by
  funext s a b
  by_cases hb : b = q
  · apply Prod.ext <;> simp [stencil, hb, K, conjugateRow, Prod.fst_sum, Prod.snd_sum,
      Finset.sum_neg_distrib]
  · simp [stencil, hb, conjugateRow]

def letters (q : Bool) : Letters S (Words S) where
  X := (ExteriorAlgebra.ι ℂ).comp (o.stencil q)
  nil u := ExteriorAlgebra.ι_sq_zero (o.stencil q u)

/-- The real spin-blind B row on the first spin coordinate of the line. -/
def line (l : Fin m) : Fine S :=
  fun s a q => if q = o.charge l then (o.B l s a, 0) else 0

/-- The mixed raw incidence u C⁻¹ Bᵀ at one retained coordinate.
In the paired frame C⁻¹ = σ J on chirality σ. -/
def incidence [Fintype S] (q : Bool) (u : Row S) (l : Fin m) (second : Bool) : ℂ :=
  (if q then (1 : ℂ) else -1) * ∑ s, ∑ a, (o.B l s a : ℂ) *
    (if second then (o.stencil q u s a (o.charge l)).1 else -(o.stencil q u s a (o.charge l)).2)

theorem incidence_other [Fintype S] (q : Bool) (u : Row S) (l : Fin m) (b : Bool)
    (h : o.charge l ≠ q) : o.incidence q u l b = 0 := by
  simp [incidence, stencil, h]

def coord [DecidableEq S] (i : Fin n) : Fine S := fun s a q =>
  if s = (o.fixed i).site ∧ a = (o.fixed i).color ∧ q = (o.fixed i).charge then
    if (o.fixed i).second then (0, 1) else (1, 0)
  else 0

def signed (q : Bool) (w : Fine S) : Words S :=
  let p := ExteriorAlgebra.ι ℂ w * ExteriorAlgebra.ι ℂ (conjugateRow w)
  if q then p else -p

def fixedSlots [DecidableEq S] (j : Choice n) : Words S :=
  (List.ofFn fun i => ExteriorAlgebra.ι ℂ
    (if j i then conjugateRow (o.coord i) else o.coord i)).prod

def fixedPairs [DecidableEq S] (j : Choice n) : Words S :=
  (List.ofFn fun i => if j i then signed (o.fixed i).charge (o.coord i) else 1).prod

def outputSlots (e : Occupation m) : Words S :=
  (List.ofFn fun l =>
    (if (e l).1 then ExteriorAlgebra.ι ℂ (o.line l) else 1) *
    (if (e l).2 then ExteriorAlgebra.ι ℂ (conjugateRow (o.line l)) else 1)).prod

def outputPairs (d : Choice m) : Words S :=
  (List.ofFn fun l => if d l then signed (o.charge l) (o.line l) else 1).prod

def output [DecidableEq S] (j : Choice n) : Words S →ₗ[ℂ] Ket m :=
  ((EuclideanSpace.equiv (ι := Occupation m) (𝕜 := ℂ)).symm.toLinearMap).comp
    ({ toFun := fun w e => o.occupied (w * o.fixedSlots j * o.outputSlots e)
       map_add' := by intros; funext e; simp [add_mul]
       map_smul' := by intros; funext e; simp [smul_mul_assoc] } : Words S →ₗ[ℂ] (Occupation m → ℂ))

/-- The complete-line sum is inside a single history. -/
def positiveRead [DecidableEq S] (j : Choice n) : Words S →ₗ[ℂ] ℂ where
  toFun w := ∑ d, o.occupied (w * o.fixedPairs j * o.outputPairs d)
  map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [smul_mul_assoc, Finset.mul_sum]

def opposite (n : ℕ) : Choice n ≃ Choice n where
  toFun f i := !(f i)
  invFun f i := !(f i)
  left_inv := by intro f; funext i; simp
  right_inv := by intro f; funext i; simp

def history [DecidableEq S] (q : Bool) : History S (Words S) (Ket m) (Choice n) where
  L := o.letters q
  out := o.output
  read := o.positiveRead
  plus := q
  flip := opposite n

theorem signed_pair [DecidableEq S] (q : Bool) (u : Row S) (j : Choice n) :
    (o.history q).onePair u j =
      (o.positiveRead j (signed q (o.stencil q u))).re := by
  cases q <;> simp [History.onePair, history, letters, Letters.pair, signed, partner_stencil]

theorem retained_coefficient [DecidableEq S] (q : Bool) (x y : Row S) (j : Choice n)
    (e : Occupation m) :
    (o.history q).out j ((o.letters q).X x * (o.letters q).X y) e =
      o.occupied (ExteriorAlgebra.ι ℂ (o.stencil q x) * ExteriorAlgebra.ι ℂ (o.stencil q y) *
        o.fixedSlots j * o.outputSlots e) := by
  rfl

end Original
end XuGap.Sprint13

#print axioms XuGap.Sprint13.Original.partner_stencil
#print axioms XuGap.Sprint13.Original.incidence_other
#print axioms XuGap.Sprint13.Original.signed_pair
#print axioms XuGap.Sprint13.Original.retained_coefficient
