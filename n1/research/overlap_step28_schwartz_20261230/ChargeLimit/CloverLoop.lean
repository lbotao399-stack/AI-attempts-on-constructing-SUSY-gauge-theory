import ChargeLimit.PlaquetteReverse
import Paper.Step24

/-! The four oriented fine loops all start at the insertion
site. Negative directions use the inverse *incoming* link. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.Clover
variable {N : ℕ+} {x y : Lattice N} {U : GaugeField N} {i j : Fin 4} {s t : Bool}
open ChargeLimit.Finite

def step (i : Fin 4) (s : Bool) : Lattice N :=
  if s then -unitStep i else unitStep i

def link (U : GaugeField N) (x : Lattice N) (i : Fin 4) (s : Bool) : SU2 :=
  if s then (U (x-unitStep i,i))⁻¹ else U (x,i)

def loop (U : GaugeField N) (x : Lattice N) (i j : Fin 4) (s t : Bool) : SU2 :=
  link U x i s * link U (x+step i s) j t *
    (link U x j t * link U (x+step j t) i s)⁻¹

def color (g : SU2) (a : Fin 3) : ℂ :=
  trace (pauli a * g.val) / (2*Complex.I)

def ori (b : Bool) : ℂ := if b then -1 else 1

def curvature (U : GaugeField N) (x : Lattice N) (i j : Fin 4) (a : Fin 3) :=
  (1/4:ℂ) * ∑ s, ∑ t, ori s * ori t * color (loop U x i j s t) a

def strength (U : GaugeField (N*2)) (x : Lattice N) :=
  curvature U (fineSite x)

lemma step_back (i : Fin 4) (s : Bool) : step (N:=N) i (!s) = -step i s := by
  cases s <;> simp [step]

lemma link_back (U : GaugeField N) (x : Lattice N) (i : Fin 4) (s : Bool) :
    link U (x+step i s) i (!s) = (link U x i s)⁻¹ := by
  cases s <;> simp [step,link,sub_eq_add_neg]

lemma reverse (U : GaugeField N) (x : Lattice N) (i j : Fin 4) (s t : Bool) :
    loop U x j i t s = (loop U x i j s t)⁻¹ := by
  simp only [loop,_root_.mul_inv_rev,inv_inv]

lemma original (U : GaugeField (N*2)) (x : Lattice N) (i j : Fin 4) (a : Fin 3) :
    color (loop U (fineSite x) i j false false) a = fieldStrength U x i j a := rfl

lemma color_inv (g : SU2) (a : Fin 3) : color g⁻¹ a = - color g a := by
  rw [color,color,pauli_inverse,neg_div]

theorem alternating (U : GaugeField N) (x : Lattice N) (i j : Fin 4) (a : Fin 3) :
    curvature U x j i a = -curvature U x i j a := by
  rw [curvature,curvature,← mul_neg]
  apply congrArg ((1/4:ℂ) * ·)
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [reverse U x i j s t,color_inv,mul_neg,mul_comm (ori t)]

lemma self_zero (U : GaugeField N) (x : Lattice N) (i : Fin 4) (a : Fin 3) :
    curvature U x i i a = 0 := by
  linear_combination (1/2:ℂ) * alternating U x i i a

theorem four_loops (U : GaugeField N) (x : Lattice N) (i j : Fin 4) (a : Fin 3) :
    curvature U x i j a = (1/4:ℂ) *
      (color (loop U x i j false false) a + color (loop U x j i false true) a +
       color (loop U x i j true true) a + color (loop U x j i true false) a) := by
  rw [reverse U x i j true false,reverse U x i j false true,color_inv,color_inv]
  simp only [curvature,Fintype.sum_bool,ori,ite_true,Bool.false_eq_true,ite_false]
  ring

end ChargeLimit.Clover
