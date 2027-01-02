import ActualExplicitIntrinsicStageRosterJan02
import Mathlib.Data.List.Sort

/-! Original native global selected key order from the one fixed
physical cutoff rank. No arbitrary global order or sector-dependent
recomputation of Fintype.equivFin is required. -/
namespace Step17Source.Occupied.IntrinsicStageJan02
noncomputable section
variable {Native Key:Type*}[Fintype Native][DecidableEq Native][DecidableEq Key]
variable (R:Finset Key)(encode:Native→Key)
local notation "rank" k=>actualPhysicalRank R (encode k)

def actualIntrinsicNativeGlobalOrderJan02:List Native:=
  (Finset.univ:Finset Native).toList.mergeSort (fun a b=>decide (rank a≤rank b))

theorem actualIntrinsicNativeGlobalOrderPermJan02:
    (actualIntrinsicNativeGlobalOrderJan02 R encode).Perm (Finset.univ:Finset Native).toList:=
  List.mergeSort_perm _ _

theorem actualIntrinsicNativeGlobalOrderNodupJan02:
    (actualIntrinsicNativeGlobalOrderJan02 R encode).Nodup:=
  (actualIntrinsicNativeGlobalOrderPermJan02 R encode).symm.nodup (Finset.nodup_toList _)

theorem actualIntrinsicNativeGlobalOrderAllJan02(k:Native):
    k∈actualIntrinsicNativeGlobalOrderJan02 R encode:=
  (actualIntrinsicNativeGlobalOrderPermJan02 R encode).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ _))

/-- Actual physical rank, held fixed before the stage's native
primary/role selection, is injective on this selected bank. -/
theorem actualIntrinsicNativeGlobalOrderStrictJan02
    (hEncode:Function.Injective encode)(hR:∀k,encode k∈R):
    (actualIntrinsicNativeGlobalOrderJan02 R encode).Pairwise (fun a b=>rank a<rank b):=by
  let l:=actualIntrinsicNativeGlobalOrderJan02 R encode
  have hP:l.Pairwise (fun a b=>rank a≤rank b):=by
    unfold l actualIntrinsicNativeGlobalOrderJan02
    let rel:=fun a b:Native=>rank a≤rank b
    letI : Std.Total rel:=⟨fun a b=>le_total (rank a) (rank b)⟩
    letI : IsTrans Native rel:=⟨fun _ _ _ h₁ h₂=>le_trans h₁ h₂⟩
    exact List.pairwise_mergeSort' rel _
  have hn:l.Pairwise (· ≠ ·):=actualIntrinsicNativeGlobalOrderNodupJan02 R encode
  have hboth:l.Pairwise (fun a b=>rank a≤rank b ∧ a≠b):=by
    clear_value l
    induction l with
    | nil=>exact .nil
    | cons a l ih=>
      rw [List.pairwise_cons] at hP hn ⊢
      exact ⟨fun b hb=>⟨hP.1 b hb,hn.1 b hb⟩,ih hP.2 hn.2⟩
  apply hboth.imp
  intro a b hab
  exact lt_of_le_of_ne hab.1 (fun he=>hab.2
    (hEncode ((actualPhysicalRankInjOn R) (hR a) (hR b) he)))

end
end Step17Source.Occupied.IntrinsicStageJan02
