import ChargeLimit.GMFields
import ChargeLimit.GMTaylor

/-! The integer mesh lies in the closed physical cube even at the Nyquist frequency. A whole unit cell stays within distance two of its sample. -/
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

lemma near (x : Space) : ‖x - sample x‖ ≤ 2 := by
  have hv : ‖corner‖ = 1 := by
    have h : ‖corner‖^2 = 1 := by
      rw [← Annulus.squares]
      norm_num [corner]
    nlinarith [norm_nonneg corner]
  rw [sample,show x - (center x - corner) = (x - center x) + corner by abel]
  exact (norm_add_le _ _).trans (by linarith [FiniteScreen.near x])

lemma label_limit (x : ZMod N.val) : |(Propagator.label x:ℝ)| ≤ N.val/2 := by
  have hv := ZMod.val_lt x
  have hh : -(N.val:ℤ) ≤ 2*Propagator.label x ∧ 2*Propagator.label x ≤ N.val := by
    unfold Propagator.label
    split <;> omega
  have h : -(N.val:ℝ) ≤ 2*Propagator.label x ∧ 2*(Propagator.label x:ℝ) ≤ N.val := by
    exact_mod_cast hh
  rw [abs_le]
  constructor <;> linarith

lemma sample_zone (hx : x ∈ boxes N) : mesh N • sample x ∈ zone := by
  obtain ⟨q,hq⟩ := mem_iUnion.mp hx
  rw [sample,FiniteScreen.center_eq hq]
  change momentum q ∈ zone
  intro a
  rw [FiniteDet.component,abs_mul,abs_of_pos (mesh_pos N)]
  apply (mul_le_mul_of_nonneg_left (label_limit (N:=N) (q a)) (mesh_pos N).le).trans_eq
  have hn := period_pos N
  rw [mesh]
  field_simp

lemma rect_radius (hx : x ∈ rect N) : ‖x‖ ≤ (N.val:ℝ) := by
  have hu := zone_radius (show mesh N • x ∈ zone from hx)
  rw [dilated_norm (mesh_pos N),mesh,div_mul_eq_mul_div,div_le_iff₀ (period_pos N)] at hu
  exact le_of_mul_le_mul_left hu (by positivity)

lemma range (hx : x ∈ boxes N ∪ rect N) : mesh N * ‖x‖ ≤ 4*Real.pi := by
  have hr : ‖x‖ ≤ 2*(N.val:ℝ) := by
    rcases hx with h|h
    · exact FiniteScreen.box_size h
    linarith [rect_radius h,period_pos N]
  refine (mul_le_mul_of_nonneg_left hr (mesh_pos N).le).trans_eq ?_
  have hn := period_pos N
  rw [mesh]
  field_simp
  ring

end ChargeLimit.VectorLoop.MeshLimit
