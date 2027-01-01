import ChargeLimit.GMLimit
import ChargeLimit.GMReading

/-! The logarithm and finite part of the true finite background determinant at the smallest nonzero external momentum, with mass proportional to the mesh. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.MeshLimit

open Annulus (axis index cell boxes)
open Screening (mesh mesh_pos)
open FiniteDet (momentum corner)
variable {i j : Fin 4} {r s t l h g μ L C D δ : ℝ} {x y u v w : Space}
  {p : Base} {N : ℕ+} {k : Lattice N}
open FiniteScreen (center period_pos real_top mesh_limit eventually_four)
variable {m R : ℝ}
open FiniteScreen (openCube closedCube cube_ae open_eventually outside_eventually)

def correction (i j : Fin 4) (m : ℝ) := (∫ x, remainder i j m x) / zoneVolume

def constant (i j : Fin 4) (m : ℝ) :=
  finitePart i j + correction i j m - beta * Real.log (2*Real.pi*m)

lemma length_eq (N : ℕ+) (m : ℝ) : length N m = (N.val:ℝ) / (2*Real.pi*m) := by
  rw [length,mesh,div_mul_eq_mul_div,inv_div]

lemma diverges (hm : 0 < m) : Tendsto (fun N => length N m) atTop atTop := by
  simp_rw [length_eq]
  exact real_top.atTop_div_const (by positivity)

theorem comparison (hm : 0 < m) (i j : Fin 4) :
    Tendsto (fun N => reading N i j m - reference i j (length N m)) atTop
      (𝓝 (correction i j m)) := by
  refine ((discrepancy hm i j).div_const zoneVolume).congr fun N => ?_
  rw [sub_div,reading_eq N i j hm.ne',cube_integral]

theorem asymptotic (e : i ≠ j) (hm : 0 < m) :
    Tendsto (fun N : ℕ+ => reading N i j m - (-11/(3*Real.pi^2))*Real.log N.val)
      atTop (𝓝 (constant i j m)) := by
  have ht := (((subtracted_limit e).comp (diverges hm)).add (comparison hm i j)).sub
    (tendsto_const_nhds (x:=beta * Real.log (2*Real.pi*m)))
  refine ht.congr fun N => ?_
  simp only [Function.comp_apply,length_eq,Real.log_div (period_pos N).ne'
    (by positivity : 2*Real.pi*m ≠ 0),beta]
  ring

end ChargeLimit.VectorLoop.MeshLimit
