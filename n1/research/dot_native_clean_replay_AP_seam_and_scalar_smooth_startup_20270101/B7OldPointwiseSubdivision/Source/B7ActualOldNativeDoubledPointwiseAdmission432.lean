import B7ActualOldNativeDoubledParityReplicaWilson432
import XuGap.ActualU1GaugeAdmissionU01

/-! Exact pointwise subdivision and cutoff transfer. This is a map from
an original old coarse configuration into one fine configuration, not
a Haar pushforward or equality of interacting lattice laws. -/
noncomputable section
namespace B7ActualOldNativeDoubledNode
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n][n.AtLeastTwo]

theorem old_groupFace_reverse {m:ℕ}[NeZero m](U:Config m)(x:Site m)(a b:Fin 4):
    groupFace U x b a=(groupFace U x a b)⁻¹:=by
  unfold groupFace
  group

theorem old_plaquette_reverse {m:ℕ}[NeZero m](U:Config m)(x:Site m)(a b:Fin 4):
    plaquette U x b a=star (plaquette U x a b):=by
  rw [←groupFace_fundamental,old_groupFace_reverse,fund_inv,groupFace_fundamental]

theorem actual_old_admitted_all_face (U:Config n)(β:ℝ)(h:gaugeDensity β U≠0)
    (x:Site n)(a b:Fin 4)(hab:a≠b):
    ‖plaquette U x a b-(1:Mat2)‖<1/120:=by
  rcases lt_or_gt_of_ne hab with hh|hh
  · rw [←norm_neg,neg_sub]
    exact actual_plaquette_admitted β U h x a b hh
  · rw [old_plaquette_reverse U x b a,←star_one,←star_sub,norm_star,←norm_neg,neg_sub]
    exact actual_plaquette_admitted β U h x b a hh

theorem actual_replica_admission (U:Config n)(ε:ℝ)(hε:0≤ε)
    (h:∀x:Site n,∀a b:Fin 4,a≠b→‖plaquette U x a b-(1:Mat2)‖≤ε):
    centerLinks (parityReplica U)=U ∧
      ∀z:Site (2*n),∀a b:Fin 4,a≠b→‖plaquette (parityReplica U) z a b-(1:Mat2)‖≤ε:=by
  refine ⟨replica_center U,?_⟩
  intro z a b hab
  rw [←groupFace_fundamental,replica_face U z a b hab]
  split
  · rw [groupFace_fundamental]
    exact h (parent z) a b hab
  · have hu:fundamental (1:SU2)=(1:Mat2):=rfl
    rw [hu,sub_self,norm_zero]
    exact hε

theorem actual_old_admitted_replica (U:Config n)(β ε:ℝ)(h:gaugeDensity β U≠0)(hε:1/120≤ε):
    centerLinks (parityReplica U)=U ∧
      ∀z:Site (2*n),∀a b:Fin 4,a≠b→‖plaquette (parityReplica U) z a b-(1:Mat2)‖≤ε:=
  actual_replica_admission U ε (by linarith) (fun x a b hab=>(actual_old_admitted_all_face U β h x a b hab).le.trans hε)
end B7ActualOldNativeDoubledNode
#print axioms B7ActualOldNativeDoubledNode.actual_replica_admission
#print axioms B7ActualOldNativeDoubledNode.actual_old_admitted_replica
