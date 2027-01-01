import ChargeLimit.IRMesh
import ChargeLimit.IRUniform

/-! No discarded soft cells. A transverse AP coordinate protects the interpolation segment. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}
open Annulus (axis index)
open Screening (mesh mesh_pos)
open Propagator (momentum)
variable {N : ℕ+} {k : Lattice N}

lemma remains (k : Lattice N) (j : Fin 4) (hs : |s| ≤ ratio k) :
    1/8 ≤ ‖omega k + s • axis j‖ := by
  rcases le_total (ratio k) (1/2) with ht|ht
  · have hh := norm_sub_le (omega k + s • axis j) (s • axis j)
    rw [add_sub_cancel_right,omega_unit,norm_smul,Annulus.axis_norm,Real.norm_eq_abs,
      mul_one] at hh
    linarith
  obtain ⟨l,hl⟩ := exists_ne j
  have hh := PiLp.norm_apply_le (omega k + s • axis j) l
  rw [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,axis_apply,if_neg hl,mul_zero,
    add_zero,omega,PiLp.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,
    abs_of_pos (ratio_pos k)] at hh
  rw [omega]
  nlinarith [(Annulus.center_bounds k l).1]

theorem allowed (n : 4 ≤ N.val) (k : Lattice N) (j : Fin 4) :
    Allowed j (rad k) (omega k) (ratio k) := by
  intro s hs
  refine ⟨⟨(rad_pos _).le,radius_le _⟩,omega_unit _,
    abs_le.mp (hs.trans (ratio_le k)),?_,remains k j hs,?_⟩
  · rw [abs_mul,abs_of_pos (rad_pos k)]
    exact (mul_le_mul_of_nonneg_left hs (rad_pos _).le).trans
      ((multiply k).le.trans (step_le n))
  intro a
  have he : rad k * omega k a = momentum k a := congrFun (placement k) a
  rw [he]
  exact abs_le.mpr ⟨(Propagator.zone k a).1.le,(Propagator.zone k a).2⟩

end ChargeLimit.Infrared
