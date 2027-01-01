import ChargeLimit.FSInteriorLimit
import ChargeLimit.FSDifference

/-! Physical-scale pointwise bound without a periodic extension of the Wilson zone. -/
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

lemma snap_bound (i j : Fin 4) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : ℕ+}, 4 ≤ N.val → ∀ {x : Space}, 0 < ‖x‖ → (N.val:ℝ) • x ∈ boxes N →
    |hard i j (snap N x)| ≤ C/‖x‖^3 := by
  obtain ⟨K,hK,h⟩ := radial_bound i j
  refine ⟨8*(2*Real.pi*K),by positivity,?_⟩
  intro N n x hx hmem
  obtain ⟨k,hk⟩ := mem_iUnion.mp hmem
  have hn := period_pos N
  have hb := Annulus.bound hk
  rw [VectorLoop.dilated_norm hn] at hb
  have ht : 0 < ‖index k‖ := Infrared.size_pos k
  rw [snap,center_eq hk,hard_scaled,abs_mul,abs_of_pos (pow_pos hn 4)]
  refine (mul_le_mul_of_nonneg_left (h n k) (by positivity : 0 ≤ (N.val:ℝ)^4)).trans ?_
  rw [mesh]
  have he : 1/‖index k‖^3 ≤ 1/((N.val:ℝ)*‖x‖/2)^3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
  calc
    _ = (N.val:ℝ)^4 * (K * (2*Real.pi / N.val)) * (1/‖index k‖^3) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ (N.val:ℝ)^4 * (K * (2*Real.pi / N.val)))).trans_eq (by field_simp; ring)

lemma edge_bound (i j : Fin 4) (hx : 0 < ‖x‖) :
    |edge i j x| ≤ 192/‖x‖^3 := by
  unfold edge
  split
  · rename_i h
    apply (Annulus.bound_lead x i j).trans
    rw [Annulus.radial]
    field_simp
    linarith
  rw [abs_zero]
  positivity

end ChargeLimit.FiniteScreen
