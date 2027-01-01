import ChargeLimit.FSCover
import ChargeLimit.FSVariation

/-! Continuity of the physical correction at all nonzero momenta strictly inside the Brillouin cube. -/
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

lemma cube_radius (hx : x ∈ openCube) : ‖x‖ ≤ 1 := by
  have h : ‖x‖^2 ≤ ∑ _ : Fin 4, ((1:ℝ)/2)^2 := by
    rw [← Annulus.squares]
    exact Finset.sum_le_sum fun a _ => sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]; exact (hx a).le)
  norm_num at h
  nlinarith

lemma physical_zone (hx : x ∈ openCube) (hn : 0 < ‖x‖) (i : Fin 4) :
    (2*Real.pi*‖x‖,unitDir x,0) ∈ Infrared.zone i := by
  have hu := VectorLoop.unit_norm hn.ne'
  refine ⟨⟨by positivity,mul_le_of_le_one_right (by positivity) (cube_radius hx)⟩,
    hu,by norm_num,by simp; positivity,by simp [hu]; norm_num,?_⟩
  intro a
  change |2 * Real.pi * ‖x‖ * (unitDir x) a| ≤ Real.pi
  rw [unitDir,PiLp.smul_apply,smul_eq_mul,mul_assoc,mul_inv_cancel_left₀ hn.ne',
    abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  nlinarith [Real.pi_pos,hx a]

lemma smooth_curvature (hu : (r,u,0) ∈ Infrared.zone j) (i : Fin 4) :
    ContinuousAt (fun p : ℝ × Space => curvature i j p.1 p.2) (r,u) := by
  have hs := Infrared.dir_smooth (Infrared.dir_smooth (Infrared.regular i hu))
  exact (hs.continuousAt.comp (x:=(r,u)) (f:=fun p : ℝ × Space => (p.1,p.2,(0:ℝ))) (by fun_prop)).div_const (2:ℝ)

end ChargeLimit.FiniteScreen
