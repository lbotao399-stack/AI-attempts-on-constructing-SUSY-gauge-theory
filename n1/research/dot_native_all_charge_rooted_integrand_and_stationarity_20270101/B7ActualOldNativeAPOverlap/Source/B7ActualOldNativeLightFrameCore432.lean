import B7ActualOldNativeLightColorEqual432
import B7ActualOldAuthorSiteCoordinateCore432
import ActualPortColorBasisFullOverlap432

/-! Exact original all-AP raw link configuration and spin/color/site
reindex into the actual native real-color frame, without a Paper target
or any change of Haar law. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open Matrix Complex YM YM.CF YM.Lattice YM.CF.Lat YM.CF.SU
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker
open B7ActualOldAuthorSiteCoordinate B7ActualOldAuthorPhysicalGroup B7ActualOldAuthorColor
open XuGap.ActualFiniteSU2OverlapU01
variable (N:Side)
local instance : NeZero N.val:=⟨N.ne_zero⟩

def oldNativeGauge (cut:YM.Lattice.Site N)(U:Config N.val):RLink N YM.CF.SU.E:=
  fun e=>groupEquiv (U ((siteEquiv N cut).symm e.1,e.2))

theorem oldNativeGauge_read (cut:YM.Lattice.Site N)(U:Config N.val)(x:NativeSite N)(i:Fin 4):
    oldNativeGauge N cut U (siteEquiv N cut x,i)=groupEquiv (U (x,i)):=by
  unfold oldNativeGauge
  rw [Equiv.symm_apply_apply]

theorem oldNativeSeam_equal (cut : YM.Lattice.Site N) (x : NativeSite N) (i : Fin 4) :
    XuGap.ActualFiniteSU2OverlapU01.spinSeam x i =
      (if siteEquiv N cut x i = cut i then -1 else 1 : ℂ) := by
  unfold XuGap.ActualFiniteSU2OverlapU01.spinSeam
  congr 1
  apply propext
  rw [site_apply]
  let f := XuGap.ActualFiniteSU2OverlapU01.coord x i
  change f.val+1=N.val ↔ ZMod.finEquiv N.val f + cut i + 1 = cut i
  rw [finEquiv_cast]
  constructor
  · intro h
    have z : (f.val : ZMod N.val) + 1 = 0 := by
      rw [← Nat.cast_one,← Nat.cast_add,h,ZMod.natCast_self]
    calc
      _ = ((f.val : ZMod N.val) + 1) + cut i := by abel
      _ = _ := by simp [z]
  · intro h
    have z : (f.val : ZMod N.val) + 1 = 0 := by
      apply add_right_cancel (b:=cut i)
      calc
        _ = (f.val : ZMod N.val) + cut i + 1 := by abel
        _ = _ := by simpa using h
    rw [← Nat.cast_one,← Nat.cast_add] at z
    have z' := congrArg ZMod.val z
    rw [ZMod.val_natCast,ZMod.val_zero] at z'
    have hle : f.val+1 ≤ N.val := f.isLt
    by_contra hn
    rw [Nat.mod_eq_of_lt (lt_of_le_of_ne hle hn)] at z'
    omega


def oldNativeSlotEquiv (cut:YM.Lattice.Site N):XuGap.ActualFiniteSU2OverlapU01.Slot N.val≃Tx N (Fin 3):=
  Equiv.prodCongr (siteEquiv N cut) (Equiv.refl _)

def oldNativeReindex (cut:YM.Lattice.Site N):XuGap.ActualFiniteSU2OverlapU01.Op N.val≃ₐ[ℂ] YM.CF.Op (Tx N (Fin 3)):=
  Matrix.reindexAlgEquiv ℂ ℂ (oldNativeSlotEquiv N cut)

@[simp] theorem oldNativeReindex_entry (cut:YM.Lattice.Site N)(A:XuGap.ActualFiniteSU2OverlapU01.Op N.val)(p q:XuGap.ActualFiniteSU2OverlapU01.Slot N.val):
    oldNativeReindex N cut A (oldNativeSlotEquiv N cut p) (oldNativeSlotEquiv N cut q)=A p q:=by
  simp [oldNativeReindex,Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply]

@[simp] theorem oldNativeSlot_apply (cut:YM.Lattice.Site N)(p:XuGap.ActualFiniteSU2OverlapU01.Slot N.val):
    oldNativeSlotEquiv N cut p=(siteEquiv N cut p.1,p.2):=rfl

theorem oldNativeReindex_ext (cut:YM.Lattice.Site N){A B:YM.CF.Op (Tx N (Fin 3))}
    (h:∀p q:XuGap.ActualFiniteSU2OverlapU01.Slot N.val,A (oldNativeSlotEquiv N cut p) (oldNativeSlotEquiv N cut q)=B (oldNativeSlotEquiv N cut p) (oldNativeSlotEquiv N cut q)):A=B:=by
  ext p q
  obtain ⟨p,rfl⟩:=(oldNativeSlotEquiv N cut).surjective p
  obtain ⟨q,rfl⟩:=(oldNativeSlotEquiv N cut).surjective q
  exact h p q

theorem oldNativeSpinEqual (cut:YM.Lattice.Site N)(A:Matrix (Fin 4) (Fin 4) ℂ):
    oldNativeReindex N cut (liftSpin A)=spin N (Fin 3) A:=by
  apply oldNativeReindex_ext N cut
  intro p q
  rw [oldNativeReindex_entry,oldNativeSlot_apply,oldNativeSlot_apply]
  simp only [liftSpin,spin,jump_apply,Equiv.refl_apply,Matrix.kronecker_apply,
    (siteEquiv N cut).injective.eq_iff,Matrix.one_apply]
  split_ifs <;> simp_all [Matrix.one_apply]

theorem oldNativeShiftEqual (cut:YM.Lattice.Site N)(U:Config N.val)(i:Fin 4):
    oldNativeReindex N cut (XuGap.ActualFiniteSU2OverlapU01.shift U i)=
      YM.CF.Lat.shift Paper.actualPortRealColorHom432 (oldNativeGauge N cut U) cut i:=by
  apply oldNativeReindex_ext N cut
  intro p q
  rw [oldNativeReindex_entry,oldNativeSlot_apply,oldNativeSlot_apply]
  simp only [XuGap.ActualFiniteSU2OverlapU01.shift,YM.CF.Lat.shift,hop,color,jump_apply,Matrix.smul_apply,
    Matrix.kronecker_apply,Matrix.one_apply,smul_eq_mul,YM.CF.Lat.advance,Equiv.coe_fn_mk]
  simp only [←advance_equal N cut, (siteEquiv N cut).injective.eq_iff,oldNativeGauge_read]
  rw [show YM.CF.Lat.seam cut (siteEquiv N cut p.1) i=spinSeam p.1 i from (oldNativeSeam_equal N cut p.1 i).symm]
  rw [←oldNativeLightColorEqual432]
  change (if q.1=XuGap.ActualFiniteSU2OverlapU01.advance p.1 i ∧ p.2.1=q.2.1 then
      spinSeam p.1 i*(adjColor (U (p.1,i)) p.2.2 q.2.2:ℂ) else 0)=
    if XuGap.ActualFiniteSU2OverlapU01.advance p.1 i=q.1 then
      spinSeam p.1 i*((1:Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1*oldAdj (U (p.1,i)) p.2.2 q.2.2) else 0
  by_cases h:q.1=XuGap.ActualFiniteSU2OverlapU01.advance p.1 i
  · have h':=h.symm
    by_cases v:p.2.1=q.2.1
    · rw [if_pos ⟨h,v⟩,if_pos h',Matrix.one_apply,if_pos v,one_mul] <;> rfl
    · rw [if_neg (fun a=>v a.2),if_pos h',Matrix.one_apply,if_neg v,zero_mul,mul_zero]
  · have h':=Ne.symm h
    rw [if_neg (fun a=>h a.1),if_neg h']

theorem oldNativeReindex_star (cut:YM.Lattice.Site N)(A:XuGap.ActualFiniteSU2OverlapU01.Op N.val):
    oldNativeReindex N cut (star A)=star (oldNativeReindex N cut A):=by
  apply oldNativeReindex_ext N cut
  intro p q
  rw [Matrix.star_apply,oldNativeReindex_entry,Matrix.star_apply,oldNativeReindex_entry]

theorem oldNativeReindex_real_smul (cut:YM.Lattice.Site N)(r:ℝ)(A:XuGap.ActualFiniteSU2OverlapU01.Op N.val):
    oldNativeReindex N cut ((r:ℂ) • A)=r • oldNativeReindex N cut A:=by
  rw [map_smul]
  rfl
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.oldNativeSpinEqual
#print axioms B7ActualOldOriginalObsGauge.oldNativeShiftEqual
