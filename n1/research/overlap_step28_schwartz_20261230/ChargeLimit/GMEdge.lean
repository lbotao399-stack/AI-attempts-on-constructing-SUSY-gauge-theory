import ChargeLimit.GMIntegral
import ChargeLimit.GMFar

/-! Exactly isolate the symmetric difference of the cell domain and the physical cube, including odd periods. -/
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

def excess (N : ℕ+) (i j : Fin 4) (m : ℝ) (x : Space) :=
  gridPart N i j m x - cubePart N i j m x - low N i j m x

lemma excess_int (N : ℕ+) (i j : Fin 4) (hm : 0 < m) : Integrable (excess N i j m) :=
  ((grid_int N i j m).sub (cube_int N i j hm)).sub (low_int N i j hm)

lemma excess_zero (h : x ∈ boxes N ↔ x ∈ rect N) (i j : Fin 4) (m : ℝ) :
    excess N i j m x = 0 := by
  by_cases he : x ∈ boxes N
  · simp only [excess,gridPart,cubePart,low,Set.indicator_of_mem he,Set.indicator_of_mem (h.mp he),
      Set.indicator_of_mem (show x ∈ overlap N from ⟨he,h.mp he⟩),sub_self]
  simp only [excess,gridPart,cubePart,low,Set.indicator_of_notMem he,
    Set.indicator_of_notMem (mt h.mpr he),
    Set.indicator_of_notMem (show x ∉ overlap N from fun hx => he hx.1),sub_self]

lemma rect_iff (N : ℕ+) (x : Space) :
    (N.val:ℝ) • x ∈ rect N ↔ x ∈ closedCube := by
  have hn := period_pos N
  change mesh N • (N.val:ℝ) • x ∈ zone ↔ _
  rw [smul_smul,mesh,div_mul_cancel₀ _ hn.ne']
  apply forall_congr'
  intro a
  rw [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  have hp := Real.pi_pos
  rw [← le_div_iff₀' (by positivity : 0 < 2*Real.pi)]
  field_simp

theorem excess_ae (i j : Fin 4) (m : ℝ) :
    ∀ᵐ x : Space ∂volume, Tendsto (fun N : ℕ+ =>
      scaled N.val (excess N i j m) x) atTop (𝓝 0) := by
  filter_upwards [cube_ae] with x hx
  have hu : ∀ᶠ N : ℕ+ in atTop, (N.val:ℝ) • x ∈ boxes N ↔ (N.val:ℝ) • x ∈ rect N := by
    rcases hx with h|h
    · filter_upwards [open_eventually h] with N hN
      exact iff_of_true hN ((rect_iff N x).mpr (fun a => (h a).le))
    filter_upwards [outside_eventually h] with N hN
    exact iff_of_false hN (mt (rect_iff N x).mp h)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hu] with N hN
  rw [scaled,excess_zero hN,mul_zero]

end ChargeLimit.VectorLoop.MeshLimit
