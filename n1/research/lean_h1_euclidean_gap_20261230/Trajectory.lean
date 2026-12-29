import BoostShift
import Fading

/-!
# Varying directions with a nonzero limit

A closed subspace contains the differences along a nonzero drift.
A vector orthogonal to the subspace cannot distinguish a word from
its projection to energy zero, by fixed-line mixing.
-/
noncomputable section
open Filter Topology TopologicalSpace
open scoped InnerProductSpace
namespace XuGap

variable {H L I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : JointSpectrum H} [Group L] [TopologicalSpace L]
    [SeparableSpace L] (A : LorentzAction S L)
include A in
theorem LorentzAction.mixing_path {l : Filter I} {r : I → ℝ} {d : I → FourMomentum}
    {q : FourMomentum} (hr : Tendsto r l atTop) (hd : Tendsto d l (𝓝 q))
    (hq : q ≠ 0) (v w : H) :
    Tendsto (fun i => ⟪v,S.U (r i • d i) w⟫_ℂ) l (𝓝 ⟪v,S.cut 0 w⟫_ℂ) := by
  obtain ⟨n,hn,hD⟩ := drift_nonzero q hq
  let K := S.fading l (fun i => r i • d i) v
  have diff (s : ℝ) : S.U (s • drift n q) w - w ∈ K :=
    A.drift_vanish hr hd hn v w s
  have hw : w - S.cut 0 w ∈ K.topologicalClosure := by
    rw [← K.orthogonal_orthogonal_eq_closure]
    refine (Kᗮ.mem_orthogonal' _).mpr (fun y hy => ?_)
    have eq (s : ℝ) : ⟪y,S.U (s • drift n q) w⟫_ℂ = ⟪y,w⟫_ℂ := by
      rw [← sub_eq_zero, ← inner_sub_right]
      exact (K.mem_orthogonal' _).mp hy _ (diff s)
    have lim := A.line_mixing hD y w
    simp only [eq] at lim
    rw [inner_eq_zero_symm,inner_sub_right,sub_eq_zero]
    exact tendsto_nhds_unique tendsto_const_nhds lim
  have t : Tendsto (fun i => ⟪v,S.U (r i • d i) (w-S.cut 0 w)⟫_ℂ) l (𝓝 0) :=
    S.fading_closed l _ v hw
  have fixed := S.fixed_of_ground ((S.cut_band 0).idem w)
  simpa only [map_sub,fixed,inner_sub_right,sub_add_cancel,zero_add] using
    t.add_const ⟪v,S.cut 0 w⟫_ℂ

#print axioms XuGap.LorentzAction.mixing_path
end XuGap
