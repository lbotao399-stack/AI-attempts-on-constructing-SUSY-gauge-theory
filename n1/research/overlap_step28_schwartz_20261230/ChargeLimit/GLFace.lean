import ChargeLimit.GLPath
import ChargeLimit.GLMaxwell

/-! First and mixed variations of the charged Wilson Hessian on one oriented four-link face. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {p q : Fin 4}

def turn (i : Fin 4) (r : ℝ) (w : Space) (m n p q : Fin 4) :=
  transport i r w m n q - transport i r w m n p

def phase (i : Fin 4) (r : ℝ) (w : Space) (m n : Fin 4) :=
  transport i r w m n 3

def rotated (l : ℝ) (i : Fin 4) (r : ℝ) (u w : Space) (a m n : Fin 4) :=
  (l:ℂ) * Complex.I * ∑ p, leg r u a m n p * transport i r w m n p

def alternator (r : ℝ) (v u : Space) (a b m n : Fin 4) :=
  ∑ p, ∑ q, star (leg r v a m n p) * leg r u b m n q * order p q

def vertex (l : ℝ) (i : Fin 4) (r : ℝ) (u w : Space) (a b m n : Fin 4) :=
  star (curl r (u+w) a m n) * rotated l i r u w b m n +
  star (rotated l i r (u+w) (-w) a m n) * curl r u b m n -
  (l:ℂ) * Complex.I / 2 * curl r w i m n * alternator r (u+w) u a b m n

def legMixed (l : ℝ) (i : Fin 4) (r : ℝ) (w : Space) (m n p q : Fin 4) :=
  let xp := turn i r w m n p q
  let xm := turn i r (-w) m n p q
  let yp := phase i r w m n
  let ym := phase i r (-w) m n
  (-(l:ℂ)^2) * xp * xm - yp * ym + (l:ℂ)^2 / 2 * order p q * (yp * xm + ym * xp)

def seagull (l : ℝ) (i : Fin 4) (r : ℝ) (u w : Space) (a b m n : Fin 4) :=
  ∑ p, ∑ q, star (leg r u a m n p) * leg r u b m n q * legMixed l i r w m n p q

def wilson (l : ℝ) (i : Fin 4) : Jet Pol Pol where
  base r _ u := bare r u
  hop r _ u w := of fun a b => faces (vertex l i r u w a b)
  both r _ u w := of fun a b => faces (seagull l i r u w a b)

def vector (l : ℝ) (i : Fin 4) := (wilson l i).add (completion l i)

lemma vector_flat (l : ℝ) (i : Fin 4) (r h : ℝ) (u : Space) :
    (vector l i).base r h u = principal r h u := by
  change bare r u + _ = _
  rw [bare_eq,completed_flat]

end ChargeLimit.VectorLoop
