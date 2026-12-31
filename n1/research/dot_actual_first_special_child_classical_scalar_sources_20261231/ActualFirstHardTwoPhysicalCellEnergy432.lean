import ActualFirstHardTwoPhysicalMeshRead432
import ActualOrdinaryPhysicalResidueParseval432
import ActualFirstHardTwoOwnerInput432

/-! Actual physical hard cell residues 0,1 RELATIVE TO odd
fineSite anchor (true hardMidParent convention), not raw even
floor(x/2). The raw Fourier synthesis on each true cell has the
exact single 16 energy price. No extra ordinary box or noise. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
variable {N:ℕ+}

def actualHardTwoCellSite432 (x:Paper.Lattice N)(r:HistAlias 2):Paper.Lattice (N*2):=
  actualOrdinaryPeriodicLift (Paper.fineSite x) (fun i=>(r i).val)

theorem actualHardTwoCellSite_formula432 (x:Paper.Lattice N)(r:HistAlias 2):
    actualHardTwoCellSite432 x r=fun i=>Paper.fineSite x i+(r i).val:=by
  funext i
  simp [actualHardTwoCellSite432,actualOrdinaryPeriodicLift]

/-- This is exactly the existing actual hard parent, not floor
at an unrelated even site. Raw residue at (odd+1) may wrap. -/
theorem actualHardTwoCellSite_parent432 (x:Paper.Lattice N)(r:HistAlias 2):
    hardMidParent N (actualHardTwoCellSite432 x r)=x:=by
  funext i
  have hx:(x i).val<N.val:=ZMod.val_lt _
  let d:ℕ:=(r i).val
  have hd:d<2:=(r i).isLt
  have he:actualHardTwoCellSite432 x r i=
      ((2*(x i).val+1+d:ℕ):ZMod (N*2).val):=by
    rw [actualHardTwoCellSite_formula432]
    simp [Paper.fineSite,d,Nat.cast_add]
  have hv:(actualHardTwoCellSite432 x r i).val=
      (2*(x i).val+1+d)%(2*N.val):=by
    rw [he,ZMod.val_natCast]
    change _=_
    rw [Nat.mul_comm]
  unfold hardMidParent
  rw [hv]
  have hN:0<N.val:=N.pos
  by_cases h:2*(x i).val+1+d<2*N.val
  · rw [Nat.mod_eq_of_lt h]
    have hf:(2*(x i).val+1+d+2*N.val-1)/2=(x i).val+N.val:=by omega
    rw [hf,Nat.cast_add,ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val]
  · have hlast:(x i).val+1=N.val∧d=1:=by omega
    have hz:(2*(x i).val+1+d)%(2*N.val)=0:=by
      rw [show 2*(x i).val+1+d=2*N.val by omega,Nat.mod_self]
    rw [hz]
    have hf:(0+2*N.val-1)/2=(x i).val:=by omega
    rw [hf,ZMod.natCast_zmod_val]

/-- Actual parent plus residue is a bijection of the raw fine
physical sites; this is the fixed hard cell count, including seam. -/
theorem actualHardTwoCellSite_injective432:
    Function.Injective (fun xr:Paper.Lattice N×HistAlias 2=>
      actualHardTwoCellSite432 xr.1 xr.2):=by
  rintro ⟨x,r⟩ ⟨y,s⟩ h
  have hxy:x=y:=by
    have hp:=congrArg (hardMidParent N) h
    simpa only [actualHardTwoCellSite_parent432] using hp
  subst y
  have hrs:r=s:=by
    funext i
    have hi:=congrFun h i
    simp only [actualHardTwoCellSite_formula432] at hi
    have hj:((r i).val:ZMod (N*2).val)=((s i).val:ZMod (N*2).val):=
      add_left_cancel hi
    have hr:(r i).val<(N*2).val:=by
      change (r i).val<N.val*2
      have hr:=(r i).isLt
      have hN:=N.pos
      omega
    have hs:(s i).val<(N*2).val:=by
      change (s i).val<N.val*2
      have hs:=(s i).isLt
      have hN:=N.pos
      omega
    apply Fin.ext
    simpa [ZMod.val_natCast_of_lt hr,ZMod.val_natCast_of_lt hs] using congrArg ZMod.val hj
  subst s
  rfl

theorem actualHardTwoCellSite_surjective432:
    Function.Surjective (fun xr:Paper.Lattice N×HistAlias 2=>
      actualHardTwoCellSite432 xr.1 xr.2):=by
  intro y
  let r:HistAlias 2:=fun i=>⟨((y i).val+2*N.val-1)%2,Nat.mod_lt _ (by norm_num)⟩
  refine ⟨(hardMidParent N y,r),?_⟩
  funext i
  have hN:=N.pos
  have hy:(y i).val<2*N.val:=by
    have h:=ZMod.val_lt (y i)
    change (y i).val<N.val*2 at h
    omega
  simp only [actualHardTwoCellSite_formula432]
  change ((2*((hardMidParent N y) i).val+1:ℕ):ZMod (N*2).val)+
    ((r i).val:ZMod (N*2).val)=y i
  rw [←Nat.cast_add]
  by_cases hzero:(y i).val=0
  · have hq:((hardMidParent N y) i).val=N.val-1:=by
      unfold hardMidParent
      rw [hzero,show (0+2*N.val-1)/2=N.val-1 by omega]
      exact ZMod.val_natCast_of_lt (by omega)
    have hr:(r i).val=1:=by unfold r; simp only [hzero]; omega
    rw [hq,hr,show 2*(N.val-1)+1+1=(N*2).val by change _=N.val*2;omega]
    rw [ZMod.natCast_self]
    exact (ZMod.val_injective (by simpa [hzero])).symm
  · have hq:((hardMidParent N y) i).val=((y i).val-1)/2:=by
      unfold hardMidParent
      rw [show ((y i).val+2*N.val-1)/2=((y i).val-1)/2+N.val by omega,
        Nat.cast_add,ZMod.natCast_self,add_zero]
      exact ZMod.val_natCast_of_lt (by omega)
    have hr:(r i).val=((y i).val-1)%2:=by unfold r; omega
    rw [hq,hr,show 2*(((y i).val-1)/2)+1+((y i).val-1)%2=(y i).val by omega]
    exact ZMod.natCast_zmod_val (y i)

/-- The exact raw fine physical cell enumeration, using the
original odd parent and actual parity residue. -/
def actualHardTwoCellEquiv432 (N:ℕ+):
    Paper.Lattice N×HistAlias 2≃Paper.Lattice (N*2):=
  Equiv.ofBijective (fun xr=>actualHardTwoCellSite432 xr.1 xr.2)
    ⟨actualHardTwoCellSite_injective432,actualHardTwoCellSite_surjective432⟩

/-- Actual raw mesh fiber at true hard cell residue, not a
fictitious common even-root phase. This is the physical origin of
the 16-cell normalization. -/
theorem actualHardTwoCellWave432 (x:Paper.Lattice N)(r:HistAlias 2)
    (m:LiftVector)(l:HistAlias 2):
    actualPhysicalCenteredMeshWave432 (N*2) (actualHardTwoFineMeshIndex432 N m l) 1
      (actualHardTwoCellSite432 x r)=
      actualPhysicalCenteredMeshWave432 N m 0 x*
        actualAliasPhysicalPhase432 2 (fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ)) l r:=by
  unfold actualHardTwoCellSite432
  rw [actualPhysicalCenteredMeshWaveShift432,actualHardTwoFineRootWave432]
  congr 1
  unfold actualAliasPhysicalPhase432 dotLift
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [actualHardTwoFineMeshMomentum432]
  unfold histAliasMomentum
  norm_num
  ring

/-- The real external momentum contributes only a common unit cell
phase. In the genuine hard cell the offsets are 0,1 from odd root. -/
theorem actualHardTwoAliasPhaseFactor432 (p:HistMomentum)(l r:HistAlias 2):
    actualAliasPhysicalPhase432 2 p l r=
      Complex.exp (Complex.I*∑i:Fin 4,p i/2*((r i).val:ℂ))*
        actualAliasPhysicalPhase432 2 0 l r:=by
  unfold actualAliasPhysicalPhase432
  rw [←Complex.exp_add]
  congr 1
  rw [←mul_add,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold histAliasMomentum
  norm_num
  ring

theorem actualHardTwoCommonPhaseNorm432 (p:HistMomentum)(r:HistAlias 2)
    (hp:∀i,(p i).im=0):
    ‖Complex.exp (Complex.I*∑i:Fin 4,p i/2*((r i).val:ℂ))‖=1:=by
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im,Complex.div_natCast_im,hp]

theorem actualHardTwoResidueParseval432 (p:HistMomentum)(hp:∀i,(p i).im=0)
    (a:HistAlias 2→ℂ):
    (∑r:HistAlias 2,‖actualPhysicalResidueSynthesis432 2 p a r‖^2)=
      16*(∑l:HistAlias 2,‖a l‖^2):=by
  have h (r:HistAlias 2):
      actualPhysicalResidueSynthesis432 2 p a r=
        Complex.exp (Complex.I*∑i:Fin 4,p i/2*((r i).val:ℂ))*
        actualPhysicalResidueSynthesis432 2 0 a r:=by
    unfold actualPhysicalResidueSynthesis432
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [actualHardTwoAliasPhaseFactor432]
    ring
  simp_rw [h,norm_mul,actualHardTwoCommonPhaseNorm432 p _ hp,one_mul]
  simpa using actualPhysicalResidueParseval432 2 (by norm_num) a

theorem actualHardTwoCoarseWaveNorm432 (m:LiftVector)(x:Paper.Lattice N):
    ‖actualPhysicalCenteredMeshWave432 N m 0 x‖=1:=by
  unfold actualPhysicalCenteredMeshWave432
  rw [norm_prod]
  simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem actualHardTwoCellEnergy432 (m:LiftVector)(a:HistAlias 2→ℂ)(x:Paper.Lattice N):
    (∑r:HistAlias 2,‖∑l:HistAlias 2,
      actualPhysicalCenteredMeshWave432 (N*2) (actualHardTwoFineMeshIndex432 N m l) 1
        (actualHardTwoCellSite432 x r)*a l‖^2)=16*(∑l:HistAlias 2,‖a l‖^2):=by
  let p:HistMomentum:=fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ)
  have h (r:HistAlias 2):
      (∑l:HistAlias 2,
        actualPhysicalCenteredMeshWave432 (N*2) (actualHardTwoFineMeshIndex432 N m l) 1
          (actualHardTwoCellSite432 x r)*a l)=
      actualPhysicalCenteredMeshWave432 N m 0 x*
        actualPhysicalResidueSynthesis432 2 p a r:=by
    unfold actualPhysicalResidueSynthesis432
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [actualHardTwoCellWave432]
    ring
  simp_rw [h,norm_mul,actualHardTwoCoarseWaveNorm432,one_mul]
  exact actualHardTwoResidueParseval432 p (by intro i; simp [p]) a

theorem actualHardTwoFullMeshEnergy432 (m:LiftVector)(a:HistAlias 2→ℂ):
    (∑x:Paper.Lattice (N*2),‖∑l:HistAlias 2,
      actualPhysicalCenteredMeshWave432 (N*2) (actualHardTwoFineMeshIndex432 N m l) 1 x*a l‖^2)
      = (N.val:ℝ)^4*16*(∑l:HistAlias 2,‖a l‖^2):=by
  rw [←(actualHardTwoCellEquiv432 N).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [actualHardTwoCellEquiv432,Equiv.ofBijective_apply]
  simp_rw [actualHardTwoCellEnergy432]
  simp [Fintype.card_fun,Fintype.card_zmod,Finset.sum_const,mul_assoc]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHardTwoCellSite_parent432
#print axioms Step17Source.Occupied.Marked.actualHardTwoCellEnergy432
