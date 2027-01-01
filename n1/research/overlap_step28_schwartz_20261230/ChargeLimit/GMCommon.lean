import ChargeLimit.GMGeom
import ChargeLimit.GMScale

/-! Use a single radius at two nearby points. This avoids an unbounded derivative of the choice of angular chart. -/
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

def base (h m r : ℝ) (y : Space) : Base := (h*r,m/r,r⁻¹ • y)

lemma active (hm : 0 < m) (hb : m ≤ ‖x‖) (hr : 4 ≤ ‖x‖)
    (hx : x ∈ boxes N ∪ rect N) (hy : mesh N • y ∈ zone) (hd : ‖x-y‖ ≤ 2) :
    base (mesh N) m ‖x‖ y ∈ strip := by
  have hn : 0 < ‖x‖ := hm.trans_le hb
  refine ⟨⟨mul_nonneg (mesh_pos N).le hn.le,range hx⟩,
    ⟨(div_pos hm hn).le,(div_le_one hn).mpr hb⟩,?_,?_⟩
  · change ‖‖x‖⁻¹ • y‖ ∈ Icc _ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),Set.mem_Icc,
      le_inv_mul_iff₀ hn,inv_mul_le_iff₀ hn]
    have hh := norm_sub_norm_le x y
    have hg := norm_sub_norm_le y x
    rw [norm_sub_rev] at hg
    constructor <;> linarith
  intro a
  change |mesh N * ‖x‖ * (‖x‖⁻¹ • y) a| ≤ Real.pi
  rw [← smul_eq_mul,← PiLp.smul_apply,mul_smul,smul_inv_smul₀ hn.ne']
  exact hy a

lemma base_distance (h m : ℝ) (x : Space) (hx : 0 < ‖x‖) :
    ‖base h m ‖x‖ (sample x) - base h m ‖x‖ x‖ ≤ 2/‖x‖ := by
  simp only [base,Prod.mk_sub_mk,Prod.norm_def,sub_self,norm_zero,
    max_eq_right (norm_nonneg _),← smul_sub]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),norm_sub_rev,
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (near _) (by positivity)

lemma stable (hc : Control i j δ C) (hr : 0 < ‖x‖)
    (ha : base h m ‖x‖ (sample x) ∈ strip) (hb : base h m ‖x‖ x ∈ strip) :
    |coefficient i j h m (sample x) - coefficient i j h m x| ≤ 2*C / ‖x‖^5 := by
  rw [c_scale hr i j m h (sample x),c_scale hr i j m h x,← sub_div,abs_div,abs_of_pos (pow_pos hr 4)]
  refine (div_le_div_of_nonneg_right ((hc.variation ha hb).trans
    (mul_le_mul_of_nonneg_left (base_distance h m x hr) hc.pos)) (by positivity : 0 ≤ ‖x‖^4)).trans_eq ?_
  field_simp

end ChargeLimit.VectorLoop.MeshLimit
