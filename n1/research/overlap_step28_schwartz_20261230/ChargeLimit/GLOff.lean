import ChargeLimit.GLInverse

/-! At zero relative regulator the completion retains the full first and second variations of the gauge gradient square. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}

lemma off_reg (l r : ℝ) (i : Fin 4) (u w : Space) :
    (series (regulator l i)).base r 0 u = 1 ∧
    (series (regulator l i)).hop r 0 u w = 0 ∧
    (series (regulator l i)).both r 0 u w = 0 := by
  simp [series,cube,Jet.add,Jet.mul,Jet.unit,regulator,Jet.mass]

lemma off_base (l r : ℝ) (i : Fin 4) (u : Space) : (series (regulator l i)).base r 0 u = 1 :=
  (off_reg l r i u 0).1

lemma off_first (l r : ℝ) (i : Fin 4) (u w : Space) :
    (series (regulator l i)).hop r 0 u w = 0 := (off_reg l r i u w).2.1

lemma off_second (l r : ℝ) (i : Fin 4) (u w : Space) :
    (series (regulator l i)).both r 0 u w = 0 := (off_reg l r i u w).2.2

lemma off_hop (l r : ℝ) (i : Fin 4) (u w : Space) :
    (completion l i).hop r 0 u w = ((grad l i).mul (grad l i).adj).hop r 0 u w := by
  simp only [completion,Jet.add,Jet.mass,Jet.mul,off_base,off_first,Matrix.mul_one,Matrix.mul_zero,add_zero,zero_add,Complex.ofReal_zero,
    zero_pow (by decide : (2:ℕ) ≠ 0),zero_smul]

lemma off_both (l r : ℝ) (i : Fin 4) (u w : Space) :
    (completion l i).both r 0 u w = ((grad l i).mul (grad l i).adj).both r 0 u w := by
  simp [completion,Jet.add,Jet.mass,Jet.mul,off_base,off_first,off_second]

end ChargeLimit.VectorLoop
