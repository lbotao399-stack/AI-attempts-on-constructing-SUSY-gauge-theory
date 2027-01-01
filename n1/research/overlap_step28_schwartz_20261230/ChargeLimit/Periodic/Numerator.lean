import ChargeLimit.Periodic.Fermion

/-! One bound for the full numerator of the unsubtracted observable. The fermion logarithm has the signed factor exactly once. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open Screening (mesh mesh_pos)
open RealWave (energy waves)
open Probe (faceCap)
variable {N : ℕ+} {h m n K L r t : ℝ} {i j : Fin 4} {c : Root} {s : Bool}
open HardStep (mode)
open Screening (circulation probe planes Plaq latticeSq)
variable {p : Plaq N} {x : Lattice N}
open BoxLaw (matterRatio)
open Thermal.Vacuum (curvature secant)
variable {T : Massless.Chart}

lemma fermion_remainder (i j : Fin 4) (hz : t ≠ 0) (ht : |t| * (N.val:ℝ)^2 < T.radius) :
    |Real.log (matterRatio i j N t) - t^2 * Screening.vacuum (opposite N) i j| ≤
      matterCap T * N.val^8 * t^4 := by
  have hv : Screening.vacuum (opposite N) i j =
      curvature (opposite N) (Secant.path N i j false) +
      curvature (opposite N) (Secant.path N i j true) := rfl
  have he :
      |Real.log (matterRatio i j N t) / t^2 - Screening.vacuum (opposite N) i j| ≤
      matterCap T * t^2 * N.val^8 := by
    rw [Secant.log_eq (fermion_pos i j ht),hv,add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add (fermion_phase i j false hz ht)
      (fermion_phase i j true hz ht)).trans_eq ?_)
    rw [matterCap]
    ring
  have hp := sq_pos_of_ne_zero hz
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp] at he
  exact he.trans_eq (by ring)

def jointCap (m : ℝ) (T : Massless.Chart) := taylorCap m + matterCap T

lemma jointCap_pos (m : ℝ) (T : Massless.Chart) : 0 < jointCap m T :=
  add_pos (taylorCap_pos m) (matterCap_pos T)

theorem joint_remainder (i j : Fin 4) (hm : 0 < m) (hz : t ≠ 0)
    (ht : |t| * (N.val:ℝ)^2 < T.radius) (hd : |t| < disk N m / 2) :
    |Secant.sum N i j (mesh N*m) t - Real.log (matterRatio i j N t) -
      t^2 * (RealWave.waves N i j (mesh N*m) - Screening.vacuum (opposite N) i j)| ≤
      jointCap m T * N.val^8 * t^4 := by
  rw [mul_sub,sub_sub_sub_comm,jointCap,add_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add (taylor i j hm hd) (fermion_remainder i j hz ht))

end ChargeLimit.VectorLoop.WindowBound
