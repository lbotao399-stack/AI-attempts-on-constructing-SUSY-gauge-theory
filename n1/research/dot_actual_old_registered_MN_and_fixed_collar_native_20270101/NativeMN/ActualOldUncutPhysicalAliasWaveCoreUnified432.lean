import ActualOldUncutPhysicalMixedPairCoreUnified432

/-! Actual raw native odd-cell parent/residue and genuine fine alias
plane wave. The wrapped parent contributes precisely an integer
multiple of the full physical period. No floor(x/L) substitution. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualGeneratedSeedGeometry851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

def actualOldFineAliasIndex432(L:ℕ)(m:LiftVector)(l:HistAlias L):LiftVector:=
  fun i=>m i+(M.val:ℤ)*(((l i).val:ℤ)-(((L-1)/2:ℕ):ℤ))

theorem actualOldFineCenteredParentLift432(L:ℕ)(hL:0<L)
    (hN:N.val=L*M.val)(x:Site N.val)(i:Fin 4):
    ∃d:ℤ,((coord x i).val:ℤ)=
      (L:ℤ)*((nativeCenteredParent (m:=M.val) L x i).val:ℤ)+
      actualCenteredMidResidue L (registeredResidue L hL x) i+(N.val:ℤ)*d:=by
  let b:ℕ:=(coord x i).val+(L-1)/2
  let q:ℕ:=b/L
  have hb:b%L+L*q=b:=Nat.mod_add_div b L
  have hq:q%M.val+M.val*(q/M.val)=q:=Nat.mod_add_div q M.val
  refine ⟨((q/M.val:ℕ):ℤ),?_⟩
  rw [nativeCenteredParentVal]
  unfold actualCenteredMidResidue registeredResidue
  change ((coord x i).val:ℤ)=
    (L:ℤ)*((q%M.val:ℕ):ℤ)+(((b%L:ℕ):ℤ)-(((L-1)/2:ℕ):ℤ))+
      (N.val:ℤ)*((q/M.val:ℕ):ℤ)
  have hbZ:((b%L:ℕ):ℤ)+(L:ℤ)*(q:ℤ)=(b:ℤ):=by exact_mod_cast hb
  have hqZ:((q%M.val:ℕ):ℤ)+(M.val:ℤ)*((q/M.val:ℕ):ℤ)=(q:ℤ):=by exact_mod_cast hq
  have hNZ:(N.val:ℤ)=(L:ℤ)*(M.val:ℤ):=by exact_mod_cast hN
  have hbC:(b:ℤ)=((coord x i).val:ℤ)+(((L-1)/2:ℕ):ℤ):=by
    dsimp [b]
  rw [←hqZ,hbC] at hbZ
  rw [hNZ]
  linear_combination -hbZ

theorem actualOldFineAliasMomentum432(L:ℕ)(hL:0<L)(hN:N.val=L*M.val)
    (m:LiftVector)(l:HistAlias L)(i:Fin 4):
    (actualPhysicalMeshMomentum432 N (actualOldFineAliasIndex432 (M:=M) L m l) i:ℂ)=
      histAliasMomentum L (fun i=>(actualPhysicalMeshMomentum432 M m i:ℂ)) l i:=by
  have hLC:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  have hMC:(M.val:ℂ)≠0:=by exact_mod_cast M.pos.ne'
  have hNC:(N.val:ℂ)=(L:ℂ)*(M.val:ℂ):=by exact_mod_cast hN
  unfold actualPhysicalMeshMomentum432 actualOldFineAliasIndex432 histAliasMomentum
  push_cast
  rw [hNC]
  have hc:(((L-1:ℕ):ℤ)/2:ℤ)=(((L-1)/2:ℕ):ℤ):=(Int.natCast_ediv _ _).symm
  have hcC:((((L-1:ℕ):ℤ)/2:ℤ):ℂ)=(((L-1)/2:ℕ):ℂ):=by
    simpa only [Int.cast_natCast] using congrArg (fun z:ℤ=>(z:ℂ)) hc
  rw [hcC]
  field_simp [hLC,hMC] <;> ring

theorem actualOldFineAliasNativeWave432(L:ℕ)(hL:0<L)(hN:N.val=L*M.val)
    (m:LiftVector)(l:HistAlias L)(x:Site N.val):
    actualOldNativePeriodicWave432 (actualOldFineAliasIndex432 (M:=M) L m l) x=
      actualPhysicalCenteredMeshWave432 M m 0 (nativeCenteredParent (m:=M.val) L x)*
      Complex.exp (Complex.I*(∑i,histAliasMomentum L
        (fun i=>(actualPhysicalMeshMomentum432 M m i:ℂ)) l i*
          (actualCenteredMidResidue L (registeredResidue L hL x) i:ℂ))) :=by
  unfold actualOldNativePeriodicWave432 actualPhysicalCenteredMeshWave432
  push_cast
  simp only [Int.cast_zero,sub_zero]
  rw [Finset.mul_sum,Complex.exp_sum,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨d,hd⟩:=actualOldFineCenteredParentLift432 (M:=M) L hL hN x i
  let k:=actualOldFineAliasIndex432 (M:=M) L m l
  let q:=histAliasMomentum L (fun i=>(actualPhysicalMeshMomentum432 M m i:ℂ)) l i
  let y:=((nativeCenteredParent (m:=M.val) L x i).val:ℂ)
  let r:=actualCenteredMidResidue L (registeredResidue L hL x) i
  let a:ℤ:=((l i).val:ℤ)-(((L-1)/2:ℕ):ℤ)
  have hv:((toNativeSite x i).val:ℂ)=(L:ℂ)*y+(r:ℂ)+(N.val:ℂ)*(d:ℂ):=by
    have hc:((toNativeSite x i).val:ℕ)=(coord x i).val:=by
      exact ZMod.val_natCast_of_lt (coord x i).isLt
    rw [hc]
    have h:=congrArg (fun z:ℤ=>(z:ℂ)) hd
    push_cast at h
    exact h
  have h1:(actualPhysicalMeshMomentum432 N k i:ℂ)=q:=actualOldFineAliasMomentum432 L hL hN m l i
  have hLC:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  have hNC:(N.val:ℂ)≠0:=by exact_mod_cast N.pos.ne'
  have hline:(L:ℂ)*q=(actualPhysicalMeshMomentum432 M m i:ℂ)+(2*Real.pi:ℂ)*(a:ℂ):=by
    unfold q histAliasMomentum a
    push_cast
    have hc:(((L-1:ℕ):ℤ)/2:ℤ)=(((L-1)/2:ℕ):ℤ):=(Int.natCast_ediv _ _).symm
    have hcC:((((L-1:ℕ):ℤ)/2:ℤ):ℂ)=(((L-1)/2:ℕ):ℂ):=by
      simpa only [Int.cast_natCast] using congrArg (fun z:ℤ=>(z:ℂ)) hc
    rw [hcC]
    field_simp [hLC] <;> ring
  have hperiod:q*(N.val:ℂ)=(2*Real.pi:ℂ)*(k i:ℂ):=by
    rw [←h1]
    unfold actualPhysicalMeshMomentum432
    push_cast
    field_simp [hNC] <;> ring
  have hphase:Complex.I*(actualPhysicalMeshMomentum432 N k i:ℂ)*((toNativeSite x i).val:ℂ)=
      Complex.I*(actualPhysicalMeshMomentum432 M m i:ℂ)*y+
      Complex.I*(q*(r:ℂ))+
      (((a*((nativeCenteredParent (m:=M.val) L x i).val:ℤ)+k i*d):ℤ):ℂ)*
        (2*Real.pi*Complex.I):=by
    rw [h1,hv]
    push_cast
    dsimp [y]
    linear_combination Complex.I*y*hline+Complex.I*(d:ℂ)*hperiod
  rw [hphase,Complex.exp_add,Complex.exp_add,Complex.exp_int_mul,
    Complex.exp_two_pi_mul_I,one_zpow,mul_one]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldFineAliasNativeWave432
