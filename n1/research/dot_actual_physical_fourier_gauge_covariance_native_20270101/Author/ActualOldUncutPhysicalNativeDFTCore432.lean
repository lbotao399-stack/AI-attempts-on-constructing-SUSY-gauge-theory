import ActualOldPhysicalCoordinateMeshDFTCore432

/-! True native registered periodic gauge Fourier characters. The
change from c=0 to the earlier centered DFT is a fixed momentum
phase of modulus one; no change of law or AP seam. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
open scoped BigOperators Matrix
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

def actualOldNativePeriodicWave432(m:LiftVector)(x:Site N.val):ℂ:=
  actualPhysicalCenteredMeshWave432 N m 0 (toNativeSite x)

def actualOldNativeDFT432(N:ℕ+)(a:HistAlias N.val)(x:Site N.val):ℂ:=
  actualOldNativePeriodicWave432 (actualPhysicalCenteredMeshIndex432 N a) x

def actualOldNativeDFTPhase432(N:ℕ+)(a:HistAlias N.val):ℂ:=
  ∏i:Fin 4,Complex.exp (Complex.I*
    (actualPhysicalMeshMomentum432 N (actualPhysicalCenteredMeshIndex432 N a) i:ℂ)*
    (((N.val-1)/2:ℕ):ℂ))

theorem actualOldNativeDFTPhaseNorm432(N:ℕ+)(a:HistAlias N.val):
    ‖actualOldNativeDFTPhase432 N a‖=1:=by
  unfold actualOldNativeDFTPhase432
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro i _
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem actualOldNativeDFTFromCentered432(N:ℕ+)(a:HistAlias N.val)(x:Site N.val):
    actualOldNativeDFT432 N a x=
      actualOldNativeDFTPhase432 N a*actualPhysicalDFTWave432 N a (toNativeSite x):=by
  unfold actualOldNativeDFT432 actualOldNativeDFTPhase432 actualOldNativePeriodicWave432
    actualPhysicalDFTWave432 actualPhysicalCenteredMeshWave432
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [←Complex.exp_add]
  congr 1
  push_cast
  have hc : (((N.val-1:ℕ):ℤ)/(2:ℤ))=(((N.val-1)/2:ℕ):ℤ) :=
    (Int.natCast_ediv (N.val-1) 2).symm
  have hC : ((((N.val-1:ℕ):ℤ)/(2:ℤ):ℤ):ℂ)=(((N.val-1)/2:ℕ):ℂ):=by
    simpa only [Int.cast_natCast] using congrArg (fun z:ℤ=>(z:ℂ)) hc
  rw [hC]
  ring

theorem actualOldNativeDFTColumnOrth432(N:ℕ+)(x y:Site N.val):
    (∑a:HistAlias N.val,actualOldNativeDFT432 N a x*
      (actualOldNativeDFT432 N a y)⁻¹)=if x=y then (N.val:ℂ)^4 else 0:=by
  simp_rw [actualOldNativeDFTFromCentered432]
  have he(a:HistAlias N.val):
      (actualOldNativeDFTPhase432 N a*actualPhysicalDFTWave432 N a (toNativeSite x))*
      (actualOldNativeDFTPhase432 N a*actualPhysicalDFTWave432 N a (toNativeSite y))⁻¹=
      actualPhysicalDFTWave432 N a (toNativeSite x)*
      (actualPhysicalDFTWave432 N a (toNativeSite y))⁻¹:=by
    have hn:actualOldNativeDFTPhase432 N a≠0:=by
      intro h
      have hh:=actualOldNativeDFTPhaseNorm432 N a
      simp [h] at hh
    rw [mul_inv_rev]
    field_simp [hn]
  simp_rw [he]
  rw [actualPhysicalDFTColumnOrthogonality432]
  change (if (actualOldNativeSiteEquiv432 N) x=(actualOldNativeSiteEquiv432 N) y then (N.val:ℂ)^4 else 0)=_
  simp only [(actualOldNativeSiteEquiv432 N).injective.eq_iff]

theorem actualOldNativeDFTRowOrth432(N:ℕ+)(a b:HistAlias N.val):
    (∑x:Site N.val,actualOldNativeDFT432 N a x*
      (actualOldNativeDFT432 N b x)⁻¹)=if a=b then (N.val:ℂ)^4 else 0:=by
  simp_rw [actualOldNativeDFTFromCentered432,mul_inv_rev]
  have he:∀x:Site N.val,
    (actualOldNativeDFTPhase432 N a*actualPhysicalDFTWave432 N a (toNativeSite x))*
      ((actualPhysicalDFTWave432 N b (toNativeSite x))⁻¹*(actualOldNativeDFTPhase432 N b)⁻¹)=
    (actualOldNativeDFTPhase432 N a*(actualOldNativeDFTPhase432 N b)⁻¹)*
      (actualPhysicalDFTWave432 N a (toNativeSite x)*
        (actualPhysicalDFTWave432 N b (toNativeSite x))⁻¹):=by intro x; ring
  simp_rw [he,←Finset.mul_sum]
  have hsum:(∑x:Site N.val,actualPhysicalDFTWave432 N a (toNativeSite x)*
      (actualPhysicalDFTWave432 N b (toNativeSite x))⁻¹)=
      (∑r:HistAlias N.val,actualAliasPhysicalPhase432 N.val 0 a r*
        (actualAliasPhysicalPhase432 N.val 0 b r)⁻¹):=by
    simp_rw [actualPhysicalDFTAliasPhase432]
    exact ((actualOldNativeSiteEquiv432 N).trans (actualPhysicalResidueEquiv432 N)).sum_comp
      (fun r:HistAlias N.val=>actualAliasPhysicalPhase432 N.val 0 a r*(actualAliasPhysicalPhase432 N.val 0 b r)⁻¹)
  rw [hsum,actualAliasPhysicalOrthogonality432 N.val N.pos 0]
  by_cases hab:a=b
  · subst b
    have hn:actualOldNativeDFTPhase432 N a≠0:=by
      intro h
      have hh:=actualOldNativeDFTPhaseNorm432 N a
      simp [h] at hh
    simp [hn]
  · simp [hab]

theorem actualOldNativeDFTExactInversion432(N:ℕ+)(F:Site N.val→ℂ)(x:Site N.val):
    (1/(N.val:ℂ)^4)*∑a:HistAlias N.val,actualOldNativeDFT432 N a x*
      ∑y:Site N.val,(actualOldNativeDFT432 N a y)⁻¹*F y=F x:=by
  have hN:(N.val:ℂ)≠0:=by exact_mod_cast N.pos.ne'
  have he:(∑a:HistAlias N.val,actualOldNativeDFT432 N a x*
      ∑y:Site N.val,(actualOldNativeDFT432 N a y)⁻¹*F y)=
      ∑y:Site N.val,(∑a:HistAlias N.val,actualOldNativeDFT432 N a x*
        (actualOldNativeDFT432 N a y)⁻¹)*F y:=by
    simp_rw [Finset.mul_sum,←mul_assoc,Finset.sum_mul]
    exact Finset.sum_comm
  rw [he]
  simp_rw [actualOldNativeDFTColumnOrth432]
  have hs:(∑y:Site N.val,(if x=y then (N.val:ℂ)^4 else 0)*F y)=(N.val:ℂ)^4*F x:=by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  rw [hs]
  field_simp [hN]

end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldNativeDFTPhaseNorm432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDFTFromCentered432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDFTColumnOrth432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDFTRowOrth432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDFTExactInversion432
