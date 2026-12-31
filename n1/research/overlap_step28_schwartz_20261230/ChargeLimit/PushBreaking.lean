import ChargeLimit.PushWilson
import ChargeLimit.PushSpin
import ChargeLimit.PushLink
import ChargeLimit.EquationAux

/-! The full auxiliary breaking as one joint coarse polynomial.
Kernels and spin factors have their original order and the original cut. -/

noncomputable section
open Paper MeasureTheory Filter Set Module
open scoped Topology
namespace ChargeLimit.Push
open Equation
variable {N : ℕ+} {r : Bool} {e : Edge N} {a : Fin 3}

variable {cut : Lattice N} {w : Weight N} {O A B : Mark N}
variable {R S : GaugeField N → Grassmann N} {c : SU2 → ℝ} {β : ℝ}

open LatticeWard (Current Admissible)

def response (u v : ℂ) (β : ℝ) (hc : IsCutoff c) (O : Mark N)
    (x : Lattice N) (α : Fin 4) : Coarse N := fun V =>
  u • gauge (opposite N) (wilsonFamily N β hc) O x α V +
    v • spin (opposite N) (wilsonFamily N β hc) O β x α V

def column (β : ℝ) (hc : IsCutoff c) (J : Current N) (O : Mark N)
    (x : Lattice N) (i α : Fin 4) : Coarse N := fun V =>
  G (opposite N) V * W (wilsonFamily N β hc) (fun U => O U * J x i α U) V

def breaking (u v : ℂ) (β : ℝ) (hc : IsCutoff c) (J : Current N) (O : Mark N)
    (x : Lattice N) (α : Fin 4) : Coarse N := fun V =>
  response u v β hc O x α V - (β/4:ℂ) •
    ∑ i, (column β hc J O x i α V - column β hc J O (x - unitStep i) i α V)

variable {J : Current N}

theorem combined (ho : Tame O) (u v : ℂ) (β : ℝ) (hc : IsCutoff c)
    (x : Lattice N) (α : Fin 4) :
    Carries (opposite N) (wilsonFamily N β hc) O (Equation.response u v β hc x α)
      (response u v β hc O x α) :=
  ((gauge_row ho β hc x α).linear u).plus
    ((spin_row ho (wilsonFamily N β hc) β x α).linear v)

theorem carries (ho : Tame O) (hj : Admissible J) (u v : ℂ) (β : ℝ) (hc : IsCutoff c)
    (x : Lattice N) (α : Fin 4) :
    Carries (opposite N) (wilsonFamily N β hc) O (Equation.breaking u v β hc J x α)
      (breaking u v β hc J O x α) :=
  (combined ho u v β hc x α).sub
    ((Carries.sum fun i => (both ho (hj x i α) _ _).sub
      (both ho (hj (x-unitStep i) i α) _ _)).linear (β/4))

theorem equality (ho : Tame O) (hj : Admissible J) (u v : ℂ) (β : ℝ) (hc : IsCutoff c)
    (x : Lattice N) (α : Fin 4) :
    LatticeWard.pair β c O (Equation.breaking u v β hc J x α) =
      normalized β hc (breaking u v β hc J O x α) :=
  (carries ho hj u v β hc x α).pair hc

end ChargeLimit.Push
