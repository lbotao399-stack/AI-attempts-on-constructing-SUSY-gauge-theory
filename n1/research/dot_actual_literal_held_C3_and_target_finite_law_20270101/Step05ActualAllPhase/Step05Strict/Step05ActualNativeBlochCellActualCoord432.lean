import Step05ActualNativeBlochCell432
import ActualOldUncutPhysicalCellEquivCore432
import ActualOldNativeCenteredForestCoordinateCore432

/-! Actual centered original cell coordinate rebind. Arbitrary
integer displacement from the true fine center retains its quotient
in the coarse site and residue in the fixed cell, including wrap. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairCompatiblePair851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem rawTopNativeBlochParentResidue432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (y:Site M.val)(z:RawTopBlochCoord432)(x:Site N.val)
    (hx:∀i:Fin 4,actualOldNativeCoord432 x i=(L:ZMod N.val)*((coord y i).val:ZMod N.val)+(z i:ZMod N.val)):
    let Z:=fun i=>z i+(((L-1)/2:ℕ):ℤ)
    (∀i,nativeCenteredParent (m:=M.val) L x i=((coord y i).val:ZMod M.val)+((Z i/(L:ℤ)):ZMod M.val))∧
    registeredResidue L hL x=rawTopBlochCellResidue432 L hL Z:=by
  intro Z
  have hLift(i:Fin 4):∃d:ℤ,((coord x i).val:ℤ)+(((L-1)/2:ℕ):ℤ)=Z i+(L:ℤ)*(((coord y i).val:ℤ)+(M.val:ℤ)*d):=by
    have he:((coord x i).val:ZMod N.val)=(((L:ℤ)*((coord y i).val:ℤ)+z i:ℤ):ZMod N.val):=by
      simpa [actualOldNativeCoord432,Int.cast_add,Int.cast_mul] using hx i
    obtain ⟨d,hd⟩:((N.val:ℤ)∣(L:ℤ)*((coord y i).val:ℤ)+z i-((coord x i).val:ℤ)):=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by simpa using he)
    refine ⟨-d,?_⟩
    have hN':(N.val:ℤ)=(L:ℤ)*(M.val:ℤ):=by exact_mod_cast hNM
    rw [hN'] at hd
    unfold Z
    linear_combination -hd
  constructor
  · intro i
    obtain ⟨d,hd⟩:=hLift i
    have hdiv:((coord x i).val:ℤ)+(((L-1)/2:ℕ):ℤ)=(Z i+(L:ℤ)*(((coord y i).val:ℤ)+(M.val:ℤ)*d)):=hd
    have he:(((coord x i).val:ℤ)+(((L-1)/2:ℕ):ℤ))/(L:ℤ)=
      Z i/(L:ℤ)+(((coord y i).val:ℤ)+(M.val:ℤ)*d):=by
      rw [hdiv,Int.add_mul_ediv_left _ _ (by exact_mod_cast hL.ne')]
    unfold nativeCenteredParent
    rw [←Int.cast_natCast]
    have hcast:((((coord x i).val+(L-1)/2)/L:ℕ):ℤ)=(((coord x i).val:ℤ)+(((L-1)/2:ℕ):ℤ))/(L:ℤ):=by
      push_cast
      rfl
    rw [hcast,he]
    push_cast
    simp [add_comm]
  · funext i
    apply Fin.ext
    obtain ⟨d,hd⟩:=hLift i
    unfold registeredResidue rawTopBlochCellResidue432
    simp only
    have hm:(((coord x i).val:ℤ)+(((L-1)/2:ℕ):ℤ))%(L:ℤ)=Z i%(L:ℤ):=by
      rw [hd,Int.add_mul_emod_self_left]
    rw [←hm]
    norm_cast

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeBlochParentResidue432
