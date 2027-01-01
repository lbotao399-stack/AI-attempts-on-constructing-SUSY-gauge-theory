import ChargeLimit.EquationLink
import ChargeLimit.EquationAdjoint
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! The two Pauli conventions on the actual first and last fine edges. -/
noncomputable section
open Paper Matrix
open scoped Topology
namespace ChargeLimit.Adapter
open Equation (Edge Mark flow spot turn score coarse)
variable {N : ℕ+} {x : Lattice N} {i : Fin 4} {a : Fin 3}
  {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

/-- Curve for the generator of the original Ward calculation. -/
def old (a : Fin 3) (t : ℝ) := arc a ((-1/2:ℝ)*t)

theorem tangent (a : Fin 3) (i j : Fin 2) :
    HasDerivAt (fun t => (old a t).val i j) ((-Complex.I / 2) * pauli a i j) 0 := by
  have ht : HasDerivAt (fun t => (arc a t).val i j) (Complex.I*pauli a i j)
      ((-1/2:ℝ)*0) := by simpa using arc_deriv a i j
  have h := ht.scomp (0:ℝ)
    (show HasDerivAt (fun t : ℝ => (-1/2:ℝ)*t) (-1/2) 0 from by
      simpa using (hasDerivAt_id' (0:ℝ)).const_mul (-1/2:ℝ))
  simp only [Function.comp_def,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_neg,
    Complex.ofReal_one,Complex.ofReal_ofNat] at h
  rw [show -Complex.I / 2 * pauli a i j =
    (-1 / 2 : ℂ) * (Complex.I * pauli a i j) by ring]
  exact h

def speed (r : Bool) : ℝ := if r then 1/2 else -1/2

def legacy (r : Bool) (e : Edge N) (a : Fin 3) (t : ℝ) (U : GaugeField (N*2)) :=
  flow r e a (speed r * t) U

theorem outgoing (e : Edge N) (a : Fin 3) (t : ℝ) (U : GaugeField (N*2)) :
    legacy false e a t U = Function.update U (spot false e)
      (old a t * U (spot false e)) := rfl

theorem incoming (e : Edge N) (a : Fin 3) (t : ℝ) (U : GaugeField (N*2)) :
    legacy true e a t U = Function.update U (spot true e)
      (U (spot true e) * old a t) := by
  rw [legacy,flow,Equation.right,← Equation.arc_neg,old]
  simp only [speed,↓reduceIte,neg_div,neg_mul]

theorem push (r : Bool) (e : Edge N) (a : Fin 3) (t : ℝ) (U : GaugeField (N*2)) :
    fermionLinks (legacy r e a t U) = turn r e a (speed r*t) (fermionLinks U) :=
  Equation.transport _ _ _ _ _

/-- Both derivatives use a positive turn in the old generator.
The incoming turn acts on the right. -/
def logSlope (r : Bool) (w : Weight N) (e : Edge N) (a : Fin 3) (U : GaugeField (N*2)) : ℝ :=
  _root_.deriv (fun t => Real.log (w.density (legacy r e a t U))) 0

theorem slope (r : Bool) (w : Weight N) (e : Edge N) (a : Fin 3) (U : GaugeField (N*2)) :
    logSlope r w e a U = speed r * score r w e a U := by
  simpa only [mul_zero,smul_eq_mul,logSlope,score,legacy] using deriv_comp_mul_left (speed r)
    (fun t => Real.log (w.density (flow r e a t U))) 0

theorem signed (r : Bool) (w : Weight N) (e : Edge N) (a : Fin 3) (U : GaugeField (N*2)) :
    Clover.ori r * (-(score r w e a U : ℂ)) = 2 * (logSlope r w e a U : ℂ) := by
  rw [slope]
  cases r <;> simp [speed,Clover.ori]
  ring

end ChargeLimit.Adapter
