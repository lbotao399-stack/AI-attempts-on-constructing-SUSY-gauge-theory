import Su2Spatial.Series

/-! For the second limit all four integer coordinates of a test are bounded. Spatial and temporal periods can grow at different rates. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

def inCell (b : ℕ) (x : CoverSite) : Prop := ∀ j, |x j| ≤ (b:ℤ)

def surrounds (b : ℕ) (n : Shape) : Prop := 2*b < n.space ∧ 2*b < n.time

def sameCell (b : ℕ) {n l : Shape} (U : Config n) (V : Config l) : Prop :=
  ∀ x, inCell b x → ∀ j, U (projectSite n x,j) = V (projectSite l x,j)

def cellCylinder (b : ℕ) (c : BoxScalar) : Prop :=
  cylinder b c ∧ ∀ r s, surrounds b r.geometry.n → surrounds b s.geometry.n →
    ∀ U V, sameCell b U V → c r U = c s V

inductive cellTest (b : ℕ) : BoxTest → Prop where
  | word {k : ℕ} (c : BoxScalar) (x : Fin k → CoverSlot) (hc : cellCylinder b c)
      (hb : boundedBorel c) (hx : ∀ i, inCell b (x i).1) : cellTest b (localWord c x)
  | zero : cellTest b 0
  | add {P Q} : cellTest b P → cellTest b Q → cellTest b (P + Q)

def physicalCell (b : ℕ) (P : BoxTest) : Prop :=
  cellTest b P ∧ ∀ r, invariantSource r (P r)

variable {n l : Shape} {x y : CoverSite}

theorem inCell.cube (hx : inCell b x) : inCube b x := fun i _ => hx i

theorem inCell.mono (hx : inCell b x) (h : b ≤ d) : inCell d x :=
  fun i => (hx i).trans (Int.ofNat_le.mpr h)

theorem inCell.add (hx : inCell b x) (hy : inCell d y) : inCell (b+d) (x+y) := by
  intro j
  rw [Pi.add_apply,Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (hx j) (hy j))

theorem inCell.reverse (hx : inCell b x) : inCell b (reverseTime x) := by
  intro j
  unfold reverseTime
  split <;> simpa using hx j

theorem inCell.step (j : Fin 4) : inCell 1 (coverStep j) := by
  intro i
  unfold coverStep
  split <;> simp

theorem surrounds.mono (h : surrounds d n) (h' : b ≤ d) : surrounds b n := by
  unfold surrounds at *
  omega

theorem surrounds.injective (h : surrounds b n) (hx : inCell b x) (hy : inCell b y)
    (he : projectSite n x = projectSite n y) : x = y := by
  funext j
  have hc := congrArg (fun z => coord z j) he
  dsimp only at hc
  rw [project_coord,project_coord] at hc
  have hn : 2*b < axis n j := by
    unfold axis
    split
    · exact h.2
    · exact h.1
  have ha : cls (axis n j) (x j + b) = cls (axis n j) (y j + b) := by rw [cls_add,cls_add,hc]
  have hb := congrArg (fun i : Fin (axis n j) => (i.val : ℤ)) ha
  dsimp only at hb
  rw [cls_value,cls_value] at hb
  have hx' := abs_le.mp (hx j)
  have hy' := abs_le.mp (hy j)
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at hb
  omega

end Thermal.Su2Construction
end
