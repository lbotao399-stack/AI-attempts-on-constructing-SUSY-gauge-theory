import ChargeLimit.CrossRaw
import ChargeLimit.CrossSum
import ChargeLimit.TailRange

/-! Restriction before absolute summation. The external points may
repeat and only their minimum distance to the root enters. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Cross
open Minor (Cover)
variable {N : ℕ+} {X Y : Grassmann N} {b c d f ρ : ℝ}

open Finite (MatrixZ letters mixed)
open MassBound (price row bill)
variable {t β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}

open Center (undo convertRaw delta append removed extra ext slots)
variable {x : Lattice N} {Z : MatrixZ} {l : Fin k → Paper.Field} {y : Fin k → Lattice N}

open Tail (ray ordinaryCost derivativeCost)
variable {m : ℕ}

def Far (x : Lattice N) (y : Fin k → Lattice N) (m : ℕ) :=
  ∀ j, m ≤ distance (y j) x

lemma Far.slot (h : Far x y m) (p : Component N) (hp : p ∈ slots y) : m ≤ distance p.1 x := by
  obtain ⟨_,j,hj⟩ := Finset.mem_filter.mp hp
  rw [hj]
  exact h j

lemma Far.away (h : Far x y m) (hm : 0 < m) : ∀ j, x ≠ y j := by
  intro j he
  have k := h j
  rw [he] at k
  exact hm.not_ge (k.trans (YM.Lattice.separation_self (y j)).le)

theorem linear (h : Jet ρ d (letters Z l y U) b) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hv : Regular (fermionLinks U)) (hf : Far x y m) (s : Fin 4) (a : Fin 3) :
    Cover (undo N (Center.linearCross (Center.operator U) (x,s,a) (ext Z l y U)))
      (ordinaryCost * ray m * (d*b)) ρ := by
  rw [undo_linear]
  exact single (slots y) _ h.delta (mul_nonneg hd hb)
    (Tail.ordinary_sum (opposite N) hv (x,s,a) _ hf.slot)

theorem marked (h : Jet ρ d (letters Z l y U) b) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hρ : 0 ≤ ρ) {w : Weight N} (hu : w.density U ≠ 0) (hf : Far x y m)
    (r : Bool) (j : Fin 4) (a : Fin 3) (i : Component N) :
    Cover (undo N (extra (Center.diff r (Equation.coarse r x j) a U) i (ext Z l y U)))
      (derivativeCost a * ray m * reduced ρ d b * ρ) ρ := by
  rw [undo_extra]
  refine Cover.mul ?_ (Minor.gluino_priced ρ i)
  exact two (slots y) Finset.univ _ h.reduction (reduced_nonneg hρ hd hb)
    (Tail.derivative_rows r (opposite N) x j a hu _ hf.slot)

end ChargeLimit.Cross
