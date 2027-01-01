import ChargeLimit.IRLimit
import ChargeLimit.GLTheorem

/-! A second Taylor subtraction at the actual radius. The cubic error now has a summable majorant independent of the mesh. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FiniteScreen

open Annulus (axis index cell boxes lead)
open Screening (mesh mesh_pos)
open Propagator (label momentum)
open VectorLoop (unitDir)
open Infrared (curve rad ratio omega)
variable {i j : Fin 4} {r s t h C D : ℝ} {x y u v : Space}
variable {N : ℕ+} {k : Lattice N}
open Infrared (model dir Data slide direction regular dir_smooth zone Allowed)

def curvature (i j : Fin 4) (r : ℝ) (u : Space) :=
  dir (dir (model i j)) (r,u,0) / 2

lemma curvature_zero (hu : ‖u‖ = 1) (i j : Fin 4) :
    curvature i j 0 u = Infrared.coefficient i j u := by
  rw [curvature,Infrared.base_deriv hu]
  ring

lemma variation (i j : Fin 4) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {r : ℝ} {u : Space}, (r,u,0) ∈ zone j →
    |curvature i j r u - curvature i j 0 u| ≤ C*r := by
  obtain ⟨C,hC,h⟩ := Infrared.compact_lip i j
  refine ⟨C/2,by positivity,?_⟩
  intro r u hr
  have ht : ‖((r,u,(0:ℝ)):Data) - (0,u,0)‖ ≤ r := by
    simpa using Infrared.distance (x:=0) (s:=0) (r:=r) hr.1.1 (by simp) u
  rw [curvature,curvature,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_div_of_nonneg_right ((h _ hr _ (Infrared.base j hr.2.1)).trans
    (mul_le_mul_of_nonneg_left ht hC)) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

lemma remainder (i j : Fin 4) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {r : ℝ} {u : Space} {t : ℝ}, 0 ≤ t → Allowed j r u t →
    |Screening.even (curve i j r u) t - curvature i j r u * t^2| ≤ C*t * t^2 := by
  obtain ⟨C,hC,h⟩ := Infrared.compact_lip i j
  refine ⟨C,hC,?_⟩
  intro r u t ht ha
  let p : Data := (r,u,0)
  apply Infrared.even_error (f':=fun s => dir (model i j) (slide p s))
    (f'':=fun s => dir (dir (model i j)) (slide p s)) ht (by positivity)
  · exact fun s hs => direction (p:=p) (t:=s) (regular i (ha s hs))
  · exact fun s hs => direction (p:=p) (t:=s) (dir_smooth (regular i (ha s hs)))
  intro s hs
  rw [curvature,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine (h _ (ha s hs) _ (ha 0 (by simpa using ht))).trans
    (mul_le_mul_of_nonneg_left ?_ hC)
  simp [Prod.norm_def,Real.norm_eq_abs,hs]

end ChargeLimit.FiniteScreen
