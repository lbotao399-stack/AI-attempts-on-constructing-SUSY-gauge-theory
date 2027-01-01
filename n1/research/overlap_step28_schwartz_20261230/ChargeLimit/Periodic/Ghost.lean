import ChargeLimit.Periodic.Gradient

/-! Stability of the normalized ghost and the resulting nonzero determinant on a disk uniform in the period. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open FiniteDet (momentum slot)
open Screening (mesh mesh_pos)
open Infrared (z)
variable {N : ℕ+} {h m n K : ℝ} {u v w : Space} {x y : Lattice N}
  {i j a b : Fin 4} {c : Root} {s : Bool} {t : ℂ}
open RealWave (Pair)
open FiniteDet (flat move translate)
open scoped ComplexConjugate
namespace Probe
variable (p : Probe)

def D (h : ℝ) (t : ℂ) := p.Aₛ h * p.G h t * p.Aₛ h

def scalarCap (m : ℝ) := 2 * gradCap m * gradCap m + 2 * 1 * 1

lemma D_eq (h : ℝ) (t : ℂ) :
    p.D h t = p.Aₛ h * p.L t * (p.R t * p.Aₛ h) + ((h:ℂ) • p.Aₛ h) * ((h:ℂ) • p.Aₛ h) := by
  have he : p.G h t = p.L t * p.R t + (h:ℂ)^2 • (1:Mat (Lattice p.N × Sc) (Lattice p.N × Sc)) := rfl
  rw [D,he,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq]
  simp only [Matrix.mul_assoc]

lemma stable_D (hm : 0 < m) : Bound p.length (scalarCap m) (p.D (p.mass m)) := by
  have hc := Bound.const le_rfl p.pos.le (scaled p.N Sc (p.mass_pos hm))
  have hb := ((p.adj_left hm).mul (p.grad_right hm) p.pos.le).add (hc.mul hc p.pos.le) p.pos.le
  rw [show p.D (p.mass m) = _ from funext (p.D_eq (p.mass m))]
  exact hb

lemma regular_D (hm : 0 < m) (ht : 2 * scalarCap m * (p.length * ‖t‖) < 1) :
    IsUnit (p.D (p.mass m) t).det :=
  ((p.stable_D hm).regular (p.start_scalar (p.mass_pos hm)) ht).1

lemma regular_G (hm : 0 < m) (ht : 2 * scalarCap m * (p.length * ‖t‖) < 1) :
    IsUnit (p.G (p.mass m) t).det := by
  have hd := (p.regular_D hm ht).ne_zero
  refine isUnit_iff_ne_zero.mpr fun h => hd ?_
  rw [D,det_mul,det_mul,h,mul_zero,zero_mul]

end Probe

end ChargeLimit.VectorLoop.WindowBound
