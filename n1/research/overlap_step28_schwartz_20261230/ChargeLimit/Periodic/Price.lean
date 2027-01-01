import ChargeLimit.Periodic.Vertex

/-! The two energy weights lose only one inverse mesh spacing on the linear term. -/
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

def pointCap (m : ℝ) := 8*(128+32/m) * scalePrice m

lemma point_pos (hm : 0 < m) : 0 < pointCap m := by
  have := scale_pos hm
  unfold pointCap
  positivity

lemma first_price (X Y : ℝ) (hm : 0 < m) (hx : mesh N * m ≤ X) (hy : mesh N * m ≤ Y) :
    X⁻¹ * (Y⁻¹ * (8*(64*Y + 64*X + 32*mesh N))) ≤ pointCap m * N.val := by
  have hh := physical_pos N hm
  have hp := mesh_pos N
  have hX := hh.trans_le hx
  have hY := hh.trans_le hy
  have h1 := (inv_le_inv₀ hX hh).mpr hx
  have h2 := (inv_le_inv₀ hY hh).mpr hy
  have h3 : mesh N * X⁻¹ ≤ 1/m := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ hX hm,one_mul]
    exact hx
  calc
    _ = 8*(64*X⁻¹ + 64*Y⁻¹ + 32*(mesh N * X⁻¹)*Y⁻¹) := by field_simp
    _ ≤ 8*(64*(mesh N * m)⁻¹ + 64*(mesh N * m)⁻¹ + 32*(1/m)*(mesh N*m)⁻¹) := by gcongr
    _ = 8*(128+32/m)*(mesh N*m)⁻¹ := by ring
    _ = pointCap m * N.val := by rw [pointCap,scale_eq]; ring

end ChargeLimit.VectorLoop.WindowBound
