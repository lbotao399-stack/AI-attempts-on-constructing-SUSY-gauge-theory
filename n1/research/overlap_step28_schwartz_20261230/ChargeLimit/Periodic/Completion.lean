import ChargeLimit.Periodic.Ghost

/-! Back-substitution of the normalized ghost inverse into the full mass-dependent completion. -/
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

lemma scale_unit (hh : 0 < h) : IsUnit (p.Aₛ h).det := by
  have he := congrArg Matrix.det (p.start_scalar hh)
  rw [det_mul,det_mul,det_one] at he
  exact isUnit_iff_ne_zero.mpr fun e => by simp [e] at he

lemma T_eq (hh : 0 < h) (t : ℂ) :
    p.T h t = ((h:ℂ) • p.Aₛ h) * (p.D h t)⁻¹ * ((h:ℂ) • p.Aₛ h) := by
  have he : p.T h t = (h:ℂ)^2 • (p.G h t)⁻¹ := rfl
  rw [he,D,Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,sq]
  rw [← Matrix.mul_assoc (p.Aₛ h),Matrix.mul_nonsing_inv _ (p.scale_unit hh),Matrix.one_mul,
    Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (p.scale_unit hh),Matrix.mul_one]

def regCap (m : ℝ) := 2 * (2 * 1 * (2 * scalarCap m)) * 1
def powerCap (m : ℝ) := 2 * regCap m * regCap m
def cubeCap (m : ℝ) := 2 * powerCap m * regCap m
def sumCap (m : ℝ) := 1 + regCap m + powerCap m + cubeCap m

lemma stable_T (hm : 0 < m) : Bound p.length (regCap m) (p.T (p.mass m)) := by
  have hh := p.mass_pos hm
  have hc := Bound.const le_rfl p.pos.le (scaled p.N Sc hh)
  have hd := (p.stable_D hm).inverse (p.start_scalar hh)
  rw [show p.T (p.mass m) = _ from funext (p.T_eq hh)]
  exact (hc.mul hd p.pos.le).mul hc p.pos.le

lemma stable_parts (hm : 0 < m) :
    Bound p.length (sumCap m) (p.S (p.mass m)) ∧
    Bound p.length (16 * cubeCap m) (fun t =>
      let X := p.T (p.mass m) t
      FiniteDet.copies (X * X * X)) := by
  have ht := p.stable_T hm
  have h₂ := ht.mul ht p.pos.le
  have h₃ := h₂.mul ht p.pos.le
  have h₀ := Bound.unit (Lattice p.N × Sc) p.pos.le
  exact ⟨(((h₀.add ht p.pos.le).add h₂ p.pos.le).add h₃ p.pos.le),h₃.lift⟩

end Probe

end ChargeLimit.VectorLoop.WindowBound
