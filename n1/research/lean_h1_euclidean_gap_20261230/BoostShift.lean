import Drift
import BoostEntries

/-!
# A translation at infinity kills differences along the drift

The entries compare two boosts of the same fixed pair. The remaining
error goes to zero by strong continuity at a finite displacement.
-/
noncomputable section
open Filter Topology TopologicalSpace
open scoped InnerProductSpace
namespace XuGap
variable {H L I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [Group L] [TopologicalSpace L] [SeparableSpace L]
    {l : Filter I}

theorem JointSpectrum.entry_zero (S : JointSpectrum H) (v : H) (x : I → FourMomentum)
    {a : I → H} (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun i => ⟪v,S.U (x i) (a i)⟫_ℂ) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_)
    (show Tendsto (fun i => ‖v‖ * ‖a i‖) l (𝓝 0) from ?_)
  · simpa only [S.unitary] using (norm_inner_le_norm (𝕜 := ℂ) v (S.U (x i) (a i)))
  · simpa only [norm_zero,mul_zero] using ha.norm.const_mul ‖v‖

variable (A : LorentzAction S L)
include A in
theorem LorentzAction.drift_vanish {r : I → ℝ} {d : I → FourMomentum}
    {q : FourMomentum} (hr : Tendsto r l atTop) (hd : Tendsto d l (𝓝 q))
    {n : Spatial} (hn : ‖n‖ = 1) (v w : H) (s : ℝ) :
    Tendsto (fun i => ⟪v,S.U (r i • d i) (S.U (s • drift n q) w - w)⟫_ℂ) l (𝓝 0) := by
  let x (i) := r i • d i
  let u (i) := 1 + s/r i
  let y (i) := rapidityMap n (u i) (x i)
  have hu : Tendsto u l (𝓝 (1:ℝ)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_nhds (x := s) |>.div_atTop hr)
  have z : Tendsto (fun i => ⟪v,S.U (y i) w⟫_ℂ - ⟪v,S.U (x i) w⟫_ℂ) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    filter_upwards [hu.eventually (A.uniform_boost v w n hn hε)] with i hi
    simpa only [dist_zero_right,← dist_eq_norm] using hi (x i)
  have h : Tendsto (fun i => S.U (y i - x i) w) l (𝓝 (S.U (s • drift n q) w)) :=
    ((S.U_strong w).tendsto _).comp (drift_limit hr hd n s)
  have e := S.entry_zero v x (show Tendsto (fun i => S.U (s • drift n q) w -
      S.U (y i - x i) w) l (𝓝 0) from by simpa only [sub_self] using h.const_sub (S.U (s • drift n q) w))
  have t := e.add z
  simp only [map_sub, inner_sub_right,← ContinuousLinearMap.mul_apply, ← S.U_add,
    add_sub_cancel,sub_add_sub_cancel,zero_add] at t
  simpa only [x,map_sub,inner_sub_right,← ContinuousLinearMap.mul_apply,← S.U_add] using t

#print axioms XuGap.JointSpectrum.entry_zero
#print axioms XuGap.LorentzAction.drift_vanish
end XuGap
