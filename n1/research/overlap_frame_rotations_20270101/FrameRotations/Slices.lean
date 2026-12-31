import FrameRotations.Laurent
import WardLib.Sl2Weight

/-! A diagonal leg in either spin factor. Polynomial dependence controls extension from a sequence even for discontinuous choices of coordinates. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
namespace FrameRotations

def leg (b : Bool) (z : ℂˣ) : G :=
  if b then (Sl2.dg z,1) else (1,Sl2.dg z)

theorem leg_mul (b : Bool) (x y : ℂˣ) : leg b (x*y) = leg b x * leg b y := by
  cases b <;> simp [leg,Sl2.dg_mul,Prod.mul_def]

theorem leg_one (b : Bool) : leg b 1 = 1 := by
  cases b <;> simp [leg,Sl2.dg_one]

theorem leg_pow (b : Bool) (x : ℂˣ) (n : ℕ) : leg b (x^n) = (leg b x)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,leg_one]
  | succ _ ih => rw [pow_succ,pow_succ,leg_mul,ih]

theorem dg_cleared (i j : Fin 2) : Cleared (fun z => (Sl2.dg z).1 i j) := by
  fin_cases i <;> fin_cases j
  · exact .direct
  · exact .const 0
  · exact .const 0
  · exact .inverse

theorem entries_cleared (b : Bool) (i : Bool × Fin 2 × Fin 2) :
    Cleared (fun z => entries (leg b z).1 (leg b z).2 i) := by
  rcases i with ⟨a,i,j⟩
  cases b <;> cases a
  · exact dg_cleared i j
  · exact .const _
  · exact .const _
  · exact dg_cleared i j

theorem restriction (b : Bool) {f : G → ℂ} (h : Pol f) : Cleared fun z => f (leg b z) := by
  obtain ⟨p,e⟩ := h
  simp only [e]
  clear e
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact .const _
  | add p q a d => simp only [map_add]; exact a.add d
  | mul_X p j a => simp only [map_mul,MvPolynomial.eval_X]; exact a.mul (entries_cleared b j)

end FrameRotations

#print axioms FrameRotations.leg_mul
#print axioms FrameRotations.leg_one
#print axioms FrameRotations.leg_pow
#print axioms FrameRotations.dg_cleared
#print axioms FrameRotations.entries_cleared
#print axioms FrameRotations.restriction
