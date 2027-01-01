import ChargeLimit.GLFlatGhost

/-! Inverse transfer rules with both shifted paths, and the exact finite geometric completion of the gauge square. -/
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

abbrev Symbol (A : Type) := ℝ → ℝ → Space → Mat A A

def inverseHop (P : Jet A A) (F : Symbol A) (r h : ℝ) (u w : Space) :=
  -(F r h (u+w) * P.hop r h u w * F r h u)

def inverseJet (P : Jet A A) (F : Symbol A) : Jet A A where
  base := F
  hop := inverseHop P F
  both r h u w := -(F r h u *
    (P.both r h u w * F r h u +
      P.hop r h (u+w) (-w) * inverseHop P F r h u w +
      P.hop r h (u-w) w * inverseHop P F r h u (-w)))

def scalarInv : Symbol Sc := fun r h u => (denom r h u:ℂ)⁻¹ • (1 : Mat Sc Sc)

def regulator (l : ℝ) (i : Fin 4) := (inverseJet (ghost l i) scalarInv).mass

def cube (P : Jet Sc Sc) := (P.mul P).mul P

def series (P : Jet Sc Sc) := (((Jet.unit Sc).add P).add (P.mul P)).add (cube P)

def completion (l : ℝ) (i : Fin 4) : Jet Pol Pol :=
  let R := grad l i
  let T := regulator l i
  let S := series T
  (((R.mul S).mul S).mul R.adj).add (cube T).lift.mass

lemma scalar_inverse (l : ℝ) (i : Fin 4) (hs : Safe r h u) :
    (ghost l i).base r h u * scalarInv r h u = 1 := by
  have hn : (denom r h u:ℂ) ≠ 0 := by exact_mod_cast hs.pos.ne'
  rw [ghost_flat,scalarInv,smul_mul_assoc,mul_smul_comm,Matrix.mul_one,smul_smul,
    mul_inv_cancel₀ hn,one_smul]

end ChargeLimit.VectorLoop
