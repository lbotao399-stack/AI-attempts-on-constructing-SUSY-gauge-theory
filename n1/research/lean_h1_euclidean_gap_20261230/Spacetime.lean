import Trajectory
import Directions
import StrongBoundary

/-!
# Clustering as translations leave every compact spacetime set

This includes changing directions and paths near the light cone.
The pair of vectors stays fixed. There is no rate in this theorem.
-/
noncomputable section
open Filter Topology Set TopologicalSpace
open scoped InnerProductSpace
namespace XuGap
variable {H L ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [Group L] [TopologicalSpace L] [SeparableSpace L]

theorem LorentzAction.spacetime_mixing [CompleteSpace H] (A : LorentzAction S L) (v w : H) :
    Tendsto (fun x : FourMomentum => ⟪v,S.U x w⟫_ℂ)
      (cocompact FourMomentum) (𝓝 ⟪v,S.cut 0 w⟫_ℂ) := by
  exact escaping_directions (fun hr hd hq => A.mixing_path hr hd hq v w)

theorem JointSpectrum.strong_path_iff {I : Type*} {l : Filter I} [NeBot l]
    (S : JointSpectrum H) (x : I → FourMomentum) (w : H) :
    Tendsto (fun i => S.U (x i) w) l (𝓝 (S.cut 0 w)) ↔ S.cut 0 w = w := by
  constructor
  · intro h
    have lim := h.dist (tendsto_const_nhds (x := S.cut 0 w))
    simp only [S.translation_distance,dist_self] at lim
    exact (dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds lim)).symm
  · intro e
    simp only [e, S.fixed_of_ground e]
    exact tendsto_const_nhds

variable [CompleteSpace H] (Z : ContinuumSector S L ι)

theorem ContinuumSector.spacetime_cluster (v w : H) :
    let Ω := (Z.fields.vacuum : H)
    Tendsto (fun x : FourMomentum => ⟪v,S.U x w⟫_ℂ - ⟪Ω,w⟫_ℂ * ⟪v,Ω⟫_ℂ)
      (cocompact FourMomentum) (𝓝 0) := by
  have vac := S.vacuum_projection _ Z.fields.normalized Z.ground Z.unique
  simpa only [vac, inner_smul_right,sub_self] using
    (Z.action.spacetime_mixing v w).sub_const ⟪v,S.cut 0 w⟫_ℂ

theorem ContinuumSector.spacetime_words (l r : List (Z.fields.fields univ)) :
    let Ω := (Z.fields.vacuum : H)
    let v := (Z.fields.word l : H)
    let w := (Z.fields.word r : H)
    Tendsto (fun x : FourMomentum => ⟪v,S.U x w⟫_ℂ - ⟪Ω,w⟫_ℂ * ⟪v,Ω⟫_ℂ)
      (cocompact FourMomentum) (𝓝 0) :=
  Z.spacetime_cluster _ _

#print axioms XuGap.LorentzAction.spacetime_mixing
#print axioms XuGap.JointSpectrum.strong_path_iff
#print axioms XuGap.ContinuumSector.spacetime_cluster
#print axioms XuGap.ContinuumSector.spacetime_words
end XuGap
