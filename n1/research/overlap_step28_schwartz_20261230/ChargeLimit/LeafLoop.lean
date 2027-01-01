import ChargeLimit.TreeGauge
import ChargeLimit.TreeColor

/-! The four fine orientations on every based curve, including a wrapped seam. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

variable {s r : Bool}

def direction (s : Bool) : ℝ := if s then -1 else 1
def back (i : Fin 4) (s : Bool) : Sites N := if s then unitStep i else 0
def start (x : Sites N) (i j : Fin 4) (s r : Bool) := x - back i s - back j r

def leg (A : Edges N) (x : Sites N) (i : Fin 4) (s : Bool) :=
  if s then - A i (x-unitStep i) else A i x

def around (A : Edges N) (x : Sites N) (i j : Fin 4) (s r : Bool) :=
  leg A x i s + leg A (x+Clover.step i s) j r -
    (leg A x j r + leg A (x+Clover.step j r) i s)

theorem corners (A : Edges N) (x : Sites N) (i j : Fin 4) (s r : Bool) :
    around A x i j s r = direction s * direction r * curl A i j (start x i j s r) := by
  have hj : x - unitStep i - unitStep j + unitStep i = x - unitStep j := by abel
  have hi : x - unitStep j - unitStep i = x - unitStep i - unitStep j := by abel
  cases s <;> cases r <;>
    simp only [around,leg,Clover.step,direction,Whitney.delta,start,back,← sub_eq_add_neg,
      Bool.false_eq_true,↓reduceIte,sub_zero,hj,hi,sub_add_cancel,
      show x - unitStep i + unitStep j = x + unitStep j - unitStep i by abel,
      show x - unitStep j + unitStep i = x + unitStep i - unitStep j by abel] <;>
    ring

theorem Tangent.leg (h : Tangent U A) (x : Sites N) (i : Fin 4) (s : Bool) :
    Path (fun t => Clover.link (U t) x i s) (fun a => Tree.leg (A a) x i s) := by
  cases s
  · exact h x i
  exact reverse (h (x-unitStep i) i)

theorem Tangent.around (h : Tangent U A) (x : Sites N) (i j : Fin 4) (s r : Bool) :
    Path (fun t => Clover.loop (U t) x i j s r) (fun a => Tree.around (A a) x i j s r) := by
  simp only [Tree.around,sub_eq_add_neg]
  exact combine (combine (h.leg x i s) (h.leg (x+Clover.step i s) j r))
    (reverse (combine (h.leg x j r) (h.leg (x+Clover.step j r) i s)))

end ChargeLimit.Tree
