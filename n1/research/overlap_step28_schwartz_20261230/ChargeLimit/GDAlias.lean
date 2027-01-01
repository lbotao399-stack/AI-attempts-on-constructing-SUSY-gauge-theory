import ChargeLimit.GLPrice

/-! Both propagators agree across each boundary of the physical Brillouin cube. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}

lemma propagators (h : ℝ) (he : z 1 u = z 1 v) :
    vectorInv 1 h u = vectorInv 1 h v ∧ scalarInv 1 h u = scalarInv 1 h v := by
  have hd : diff 1 u = diff 1 v := by
    funext a
    have ha := diff_eq 1 u a
    have hb := diff_eq 1 v a
    rw [he] at ha
    simpa only [Complex.ofReal_one,one_mul] using ha.trans hb.symm
  have hl : lap 1 u = lap 1 v := by
    apply Complex.ofReal_injective
    rw [← diff_sum,← diff_sum,hd]
  simp only [vectorInv,scalarInv,transverse,longitudinal,parallelMass,fraction,denom,outer,hd,hl,
    and_self]

end ChargeLimit.VectorLoop.FiniteDet
