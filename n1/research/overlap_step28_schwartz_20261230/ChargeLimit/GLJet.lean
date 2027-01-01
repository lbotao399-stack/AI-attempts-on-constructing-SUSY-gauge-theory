import ChargeLimit.GLDifference

/-! Fourier blocks of a pair of opposite insertions, including both intermediate momenta in the mixed term. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]

abbrev Mat (A B : Type) := Matrix A B ℂ
abbrev Pol := Fin 4
abbrev Sc := Unit

structure Jet (A B : Type) where
  base : ℝ → ℝ → Space → Mat A B
  hop : ℝ → ℝ → Space → Space → Mat A B
  both : ℝ → ℝ → Space → Space → Mat A B

namespace Jet

def unit (A : Type) [DecidableEq A] : Jet A A where
  base _ _ _ := 1
  hop _ _ _ _ := 0
  both _ _ _ _ := 0

def add (P Q : Jet A B) : Jet A B where
  base r h u := P.base r h u + Q.base r h u
  hop r h u w := P.hop r h u w + Q.hop r h u w
  both r h u w := P.both r h u w + Q.both r h u w

def mass (P : Jet A B) : Jet A B where
  base r h u := (h:ℂ)^2 • P.base r h u
  hop r h u w := (h:ℂ)^2 • P.hop r h u w
  both r h u w := (h:ℂ)^2 • P.both r h u w

def adj (P : Jet A B) : Jet B A where
  base r h u := (P.base r h u)ᴴ
  hop r h u w := (P.hop r h (u+w) (-w))ᴴ
  both r h u w := (P.both r h u w)ᴴ

def mul (P : Jet A B) (Q : Jet B D) : Jet A D where
  base r h u := P.base r h u * Q.base r h u
  hop r h u w := P.base r h (u+w) * Q.hop r h u w + P.hop r h u w * Q.base r h u
  both r h u w := P.base r h u * Q.both r h u w + P.both r h u w * Q.base r h u +
    P.hop r h (u+w) (-w) * Q.hop r h u w + P.hop r h (u-w) w * Q.hop r h u (-w)

def lift (P : Jet Sc Sc) : Jet Pol Pol where
  base r h u := P.base r h u () () • (1 : Mat Pol Pol)
  hop r h u w := P.hop r h u w () () • (1 : Mat Pol Pol)
  both r h u w := P.both r h u w () () • (1 : Mat Pol Pol)

end Jet

end ChargeLimit.VectorLoop
