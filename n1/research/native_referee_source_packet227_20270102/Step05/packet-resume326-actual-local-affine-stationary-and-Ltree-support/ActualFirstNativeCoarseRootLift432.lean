import ActualFirstNativeSignedMIDGradientUltra432

/-! Original hard+soft root lattice in native raw coordinates: a true
local integer lift d of a coarse hard root is divisible by 2L, and
its quotient periodizes the genuine coarse site. No arbitrary choice
of shortest torus representative or global affine coordinate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable (N M:ℕ+)(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

theorem actualFirstNativeCoarseHardRootLift432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(y:LiftVector):
    actualFirstNativeHardRoot432 N cutF cutN (fineCenter L hL hNM (rawTopNativePeriodizeLiftSite432 (n:=M.val) y))=
    endSigned (actualFirstNativeHardRoot432 N cutF cutN (rawTopNativePeriodizeLiftSite432 (n:=N.val) 0))
      (canonicalRoute (fun j=>(2*(L:ℤ))*y j)):=by
  rw [actualFirstNativeFineCenterAffineLift432 N M L hL hNM,
    ←actualFirstAffinePeriodizeEnd432 (fun j=>(L:ℤ)*y j),actualFirstNativeHardAffineRoot432]
  congr 1
  congr 1
  funext j
  ring

theorem actualFirstNativeCoarseRootLocalLift432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (x:Site M.val)(d:LiftVector)(R:ℕ)(hd:∀j,|d j|≤(R:ℤ))
    (he:actualFirstNativeHardRoot432 N cutF cutN (fineCenter L hL hNM x)=
      endSigned (actualFirstNativeHardRoot432 N cutF cutN (rawTopNativePeriodizeLiftSite432 (n:=N.val) 0)) (canonicalRoute d)):
    ∃y:LiftVector,(∀j,|y j|≤(R:ℤ)) ∧ x=rawTopNativePeriodizeLiftSite432 (n:=M.val) y:=by
  classical
  obtain ⟨v,rfl⟩:=actualFirstNativePeriodizeLiftSurj432 x
  rw [actualFirstNativeCoarseHardRootLift432 N M L hL hNM] at he
  have hdiv(j:Fin 4):∃k:ℤ,(2*(L:ℤ))*v j-d j=((N*2).val:ℤ)*k:=by
    have hc:=congrArg (fun x=>actualA0OriginalNativeSiteCoord432 x j) he
    simp only [actualA0OriginalNativeSignedEndCoord432,canonicalRoute_net] at hc
    have hcast:(((2*(L:ℤ))*v j:ℤ):ZMod (N*2).val)=(d j:ZMod (N*2).val):=add_left_cancel hc
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast.symm
  let y:LiftVector:=fun j=>v j-(M.val:ℤ)*Classical.choose (hdiv j)
  have hN:((N*2).val:ℤ)=2*(L:ℤ)*(M.val:ℤ):=by
    change ((N.val*2:ℕ):ℤ)=_
    push_cast
    rw [show (N.val:ℤ)=(L:ℤ)*(M.val:ℤ) by exact_mod_cast hNM]
    ring
  have hy(j:Fin 4):d j=(2*(L:ℤ))*y j:=by
    have hh:=Classical.choose_spec (hdiv j)
    have hh' : 2*(L:ℤ)*v j-d j = 2*(L:ℤ)*(M.val:ℤ)*Classical.choose (hdiv j):=hh.trans (congrArg (fun z:ℤ=>z*Classical.choose (hdiv j)) hN)
    let k:ℤ:=Classical.choose (hdiv j)
    change 2*(L:ℤ)*v j-d j=2*(L:ℤ)*(M.val:ℤ)*k at hh'
    change d j=2*(L:ℤ)*(v j-(M.val:ℤ)*k)
    linear_combination -hh'
  refine ⟨y,?_,?_⟩
  · intro j
    have hh:=hd j
    rw [hy,abs_mul,abs_of_nonneg (by positivity:(0:ℤ)≤2*(L:ℤ))] at hh
    have hl:1≤2*(L:ℤ):=by omega
    exact (le_mul_of_one_le_left (abs_nonneg _) hl).trans hh
  · unfold rawTopNativePeriodizeLiftSite432
    congr 1
    funext j
    simp [y,Int.cast_sub,Int.cast_mul]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeCoarseRootLocalLift432
