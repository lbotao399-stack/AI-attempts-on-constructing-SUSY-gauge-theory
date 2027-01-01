import YM.Corona.Halo
import OriginalActualNativeOwnerFineCount851

/-! Literal author target connected-ball cover geometry from
the actual original native physical projected site metric.
Exact upstream source YM/Lattice/Support.lean and Corona/Halo.lean
at 986dd35e0c0c930b90b0cd5886fb066ff7126be0.
Source-only cross-library receiver. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeOwnerFineCount851
noncomputable section
variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "YS"=>YM.Lattice.Site M
local notation "sep"=>YM.Lattice.separation

/-- Both actual site types are literally Fin4→ZMod M.
Identify actual shortest-lift maximum metric, no shifted
physical root or different cover center. -/
theorem actualOldNativeTargetSeparationEq432(x y:YS):
    nativeSupDist x y=sep x y:=by
  apply le_antisymm
  · apply Nat.find_min' (existsRadius x y)
    let v:=YM.Lattice.lift (y-x)
    refine ⟨v,?_,?_⟩
    · funext i
      have h:=congrFun (YM.Lattice.wrap_lift (y-x)) i
      change torusShift x v i=y i
      simp only [torusShift]
      change x i+(v i:ZMod M.val)=y i
      change (v i:ZMod M.val)=y i-x i at h
      rw [h]
      abel
    · intro i
      have h:=YM.Lattice.component_le (y-x) i
      change (v i).natAbs≤sep y x at h
      rw [YM.Lattice.separation_comm y x] at h
      rw [←Int.natCast_natAbs]
      exact_mod_cast h
  · obtain ⟨v,hv,hb⟩:=nativeSupSpec x y
    have he:YM.Lattice.wrap M v=y-x:=by
      funext i
      have hh:=congrFun hv i
      change x i+(v i:ZMod M.val)=y i at hh
      change (v i:ZMod M.val)=y i-x i
      rw [←hh];abel
    rw [YM.Lattice.separation_comm x y]
    unfold YM.Lattice.separation YM.Lattice.pdist
    apply Finset.sup_le
    intro i _
    rw [←he]
    exact (YM.Lattice.Corona.lap v i).trans (by
      have hi:=hb i
      rw [←Int.natCast_natAbs] at hi
      exact_mod_cast hi)

theorem actualOldTargetHaloWitness432(b H:ℕ)(hb:0<b)(k:ℕ)(hH:H≤k*b)
    (S:Finset YS)(o:YS)(hS:∀x∈S,nativeSupDist o x≤H):
    YM.Lattice.coverNumber b S≤(k+k+1)^4:=by
  have hsub:S⊆YM.Lattice.halo (k*b) {o}:=by
    intro x hx
    exact YM.Lattice.halo_spec.mpr ⟨o,by simp,
      (by rw [←actualOldNativeTargetSeparationEq432];exact hS x hx : sep o x≤H).trans hH⟩
  exact (YM.Lattice.Corona.cover_mono hsub b).trans (YM.Lattice.Corona.tile o k b hb)

theorem actualOldTargetSupportCard432(b:ℕ)(S:Finset YS):
    S.card≤YM.Lattice.coverNumber b S*(b+b+1)^4:=by
  obtain ⟨D,h,hD⟩:=YM.Lattice.coverNumber_realized b S
  exact (Finset.card_le_card h.1).trans ((YM.Lattice.Corona.halo_size D b).trans_eq (by rw [hD]))

end
end Step17Source.Occupied.Marked
