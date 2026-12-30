import SelectedSector.Orthogonal
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Orthogonal projection coordinates for the three moving finite
subspaces of the original scalar proof. Rank stabilization follows
from the strict unit bound on the difference of projections. -/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

def plane (K : Submodule ℂ H) : H →L[ℂ] H := K.subtypeL.comp K.orthogonalProjection

theorem plane_inside (K : Submodule ℂ H) (x : H) : plane K x ∈ K :=
  (K.orthogonalProjection x).property

theorem plane_fixes (K : Submodule ℂ H) {x : H} (hx : x ∈ K) : plane K x = x :=
  congrArg Subtype.val (Submodule.orthogonalProjection_mem_subspace_eq_self (K:=K) ⟨x,hx⟩)

theorem plane_norm (K : Submodule ℂ H) : ‖plane K‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  exact (K.orthogonalProjection.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right K.orthogonalProjection_norm_le (norm_nonneg x))

omit [FiniteDimensional ℂ H] in
theorem apply_limit {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : ℕ → H →L[ℂ] V} {a : H →L[ℂ] V} (hf : Tendsto f atTop (𝓝 a))
    {x : ℕ → H} {y : H} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => f n (x n)) atTop (𝓝 (a y)) := by
  have h : Continuous (fun p : (H →L[ℂ] V) × H => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (h.tendsto (a,y)).comp (hf.prodMk_nhds hx)

theorem inject_near {P Q : H →L[ℂ] H} {K M : Submodule ℂ H}
    (hP : ∀ x ∈ K, P x = x) (hQ : ∀ x, Q x ∈ M) (h : ‖P - Q‖ < 1) :
    Module.finrank ℂ K ≤ Module.finrank ℂ M := by
  let f := (Q.toLinearMap.comp K.subtype).codRestrict M (fun x => hQ x)
  refine LinearMap.finrank_le_finrank_of_injective (f:=f) ?_
  apply LinearMap.ker_eq_bot.mp
  apply (LinearMap.ker_eq_bot' (f:=f)).mpr
  intro x he
  have hx : Q x = 0 := congrArg Subtype.val he
  have j := (P-Q).le_opNorm (x:H)
  rw [ContinuousLinearMap.sub_apply,hP _ x.property,hx,sub_zero] at j
  apply Subtype.ext
  by_contra hn
  have a : 0 < ‖(x:H)‖ := norm_pos_iff.mpr hn
  exact (not_lt.mpr j) (by simpa only [one_mul] using mul_lt_mul_of_pos_right h a)

#print axioms XuGap.SelectedSector.plane
#print axioms XuGap.SelectedSector.plane_inside
#print axioms XuGap.SelectedSector.plane_fixes
#print axioms XuGap.SelectedSector.plane_norm
#print axioms XuGap.SelectedSector.apply_limit
#print axioms XuGap.SelectedSector.inject_near
end XuGap.SelectedSector
