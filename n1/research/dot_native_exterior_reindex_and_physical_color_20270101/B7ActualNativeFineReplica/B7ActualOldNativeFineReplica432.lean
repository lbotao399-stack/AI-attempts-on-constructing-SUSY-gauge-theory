import B7ActualOldNativeLightFrameCore432
import B7ActualOldNativeDoubledPointwiseAdmission432
import ActualPortDoubledNativeNode432

/-! Pointwise native fine subdivision of the actual original ordinary
raw configuration. The old fine side is 2*n and the native fine side
is n*2; the explicit equal-period ZMod ring equivalence transports
coordinates. No gauge measure pushforward. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.SU Matrix
open scoped Matrix Matrix.Norms.L2Operator
open B7ActualOldAuthorSiteCoordinate B7ActualOldAuthorPhysicalGroup B7ActualOldNativeDoubledNode
open XuGap.ActualFiniteSU2OverlapU01
variable (N:Side)
local instance : NeZero N.val:=⟨N.ne_zero⟩

def oldZmodPeriodCongr {a b:ℕ}(h:a=b):ZMod a≃+*ZMod b:=by subst b;exact RingEquiv.refl _

def oldFineRingEquiv:ZMod (2*N.val)≃+*ZMod (More N).val:=oldZmodPeriodCongr (Nat.mul_comm _ _)

def oldFineChart:XuGap.ActualFiniteSU2OverlapU01.Site (2*N.val)≃YM.Lattice.Site (More N):=
  (siteEquiv (2*N) (-1)).trans (Equiv.piCongrRight fun _=>(oldFineRingEquiv N).toEquiv)

theorem oldFineChart_apply (z:XuGap.ActualFiniteSU2OverlapU01.Site (2*N.val))(i:Fin 4):
    oldFineChart N z i=(coord z i).val:=by
  change oldFineRingEquiv N (siteEquiv (2*N) (-1) z i)=_
  rw [standard_site_apply]
  exact map_natCast (oldFineRingEquiv N) _

theorem oldFineChart_advance (z:XuGap.ActualFiniteSU2OverlapU01.Site (2*N.val))(i:Fin 4):
    oldFineChart N (XuGap.ActualFiniteSU2OverlapU01.advance z i)=oldFineChart N z+step i:=by
  funext j
  change oldFineRingEquiv N (siteEquiv (2*N) (-1) (XuGap.ActualFiniteSU2OverlapU01.advance z i) j)=
    oldFineRingEquiv N (siteEquiv (2*N) (-1) z j)+step i j
  rw [advance_equal,Pi.add_apply]
  calc
    _=oldFineRingEquiv N (siteEquiv (2*N) (-1) z j)+oldFineRingEquiv N (step (S:=ZMod (2*N.val)) i j):=map_add (oldFineRingEquiv N) _ _
    _=_:=by
      congr 1
      by_cases h:j=i <;> simp [step,h]
      · exact map_one (oldFineRingEquiv N)
      · exact map_zero (oldFineRingEquiv N)

theorem oldNativeChart_val (x:NativeSite N)(i:Fin 4):
    (siteEquiv N (-1) x i).val=(coord x i).val:=by
  rw [standard_site_apply,ZMod.val_natCast,Nat.mod_eq_of_lt (coord x i).isLt]

theorem oldFineChart_node [N.val.AtLeastTwo](x:NativeSite N):
    oldFineChart N (siteNode x)=YM.CF.Cube.node (siteEquiv N (-1) x):=by
  funext i
  rw [oldFineChart_apply,Paper.actualPortDoubledNativeNode432]
  change ((coord (siteNode x) i).val:ZMod (More N).val)=((2*(siteEquiv N (-1) x i).val+1:ℕ):ZMod (More N).val)
  rw [oldNativeChart_val]
  rcases x with ⟨x0,x1,x2,x3⟩
  fin_cases i <;> rfl

def oldFineNativeGauge (V:Config (2*N.val)):RLink (More N) YM.CF.SU.E:=
  fun e=>groupEquiv (V ((oldFineChart N).symm e.1,e.2))

theorem oldFineNativeGauge_read (V:Config (2*N.val))(z:XuGap.ActualFiniteSU2OverlapU01.Site (2*N.val))(i:Fin 4):
    oldFineNativeGauge N V (oldFineChart N z,i)=groupEquiv (V (z,i)):=by
  unfold oldFineNativeGauge
  rw [Equiv.symm_apply_apply]

theorem oldFineReplica_links [N.val.AtLeastTwo](U:Config N.val):
    YM.CF.Cube.links (oldFineNativeGauge N (parityReplica U))=oldNativeGauge N (-1) U:=by
  funext e
  rcases e with ⟨y,i⟩
  obtain ⟨x,rfl⟩:=(siteEquiv N (-1)).surjective y
  change oldFineNativeGauge N (parityReplica U) (YM.CF.Cube.node (siteEquiv N (-1) x),i)*
    oldFineNativeGauge N (parityReplica U) (YM.CF.Cube.node (siteEquiv N (-1) x)+step i,i)=_
  rw [←oldFineChart_node N x,←oldFineChart_advance N (siteNode x) i]
  simp only [oldFineNativeGauge_read,←map_mul,oldNativeGauge_read]
  change groupEquiv (centerLinks (parityReplica U) (x,i))=groupEquiv (U (x,i))
  rw [replica_center]

theorem oldFineNative_face (V:Config (2*N.val))(z:XuGap.ActualFiniteSU2OverlapU01.Site (2*N.val))(a b:Fin 4):
    YM.Lattice.travel (oldFineNativeGauge N V) (oldFineChart N z) (YM.Lattice.square a b)=
      groupEquiv (groupFace V z a b):=by
  simp only [YM.Lattice.square,YM.Lattice.travel,YM.Lattice.Step.pos_read,YM.Lattice.Step.neg_read,
    YM.Lattice.Step.vec_pos,YM.Lattice.Step.vec_neg,mul_one]
  rw [show oldFineChart N z+step a+step b-step a=oldFineChart N z+step b by abel,
    show oldFineChart N z+step a+step b+-step a-step b=oldFineChart N z by abel]
  simp only [←oldFineChart_advance N z,oldFineNativeGauge_read,groupFace,map_mul,map_inv,_root_.mul_inv_rev,mul_assoc]

theorem oldFineReplica_guard [N.val.AtLeastTwo](U:Config N.val)(e:ℝ)(he:0≤e)
    (h:∀x:NativeSite N,∀a b:Fin 4,a≠b→
      ‖YM.CF.SU.fund (groupEquiv (groupFace U x a b))-1‖≤e ∧
      ‖(matter (groupEquiv (groupFace U x a b))).val-1‖≤e):
    Guard (oldFineNativeGauge N (parityReplica U)) e:=by
  constructor
  · intro y a b hab
    obtain ⟨z,rfl⟩:=(oldFineChart N).surjective y
    rw [oldFineNative_face,replica_face U z a b hab]
    split
    · exact (h (parent z) a b hab).1
    · change ‖YM.CF.SU.fund (groupEquiv 1)-1‖≤e
      rw [map_one,YM.CF.SU.fund_one,sub_self,norm_zero]
      exact he
  · intro y a b hab
    obtain ⟨z,rfl⟩:=(oldFineChart N).surjective y
    rw [oldFineNative_face,replica_face U z a b hab]
    split
    · exact (h (parent z) a b hab).2
    · rw [map_one,map_one]
      change ‖(1:YM.CF.Op YM.CF.SU.Slot)-1‖≤e
      rw [sub_self,norm_zero]
      exact he
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.oldFineReplica_links
#print axioms B7ActualOldOriginalObsGauge.oldFineReplica_guard
