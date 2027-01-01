import ActualOldUncutPhysicalCellEquivCore432
import ActualOldUncutPhysicalCellAliasGramCore432

/-! Literal physical mesh wave and finite DFT on the actual native
coordinate set Fin4→ZMod N, the same underlying type as Paper.Lattice.
No Paper namespace shadow or alternative coordinate model. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}
def actualPhysicalMeshMomentum432 (N:ℕ+)(m:LiftVector):Momentum:=
  fun i=>2*Real.pi*(m i:ℝ)/(N.val:ℝ)

def actualPhysicalCenteredMeshWave432 (N:ℕ+)(m:LiftVector)(c:ℤ)
    (x:NativeSite N.val):ℂ:=
  ∏i:Fin 4,Complex.exp (Complex.I*(actualPhysicalMeshMomentum432 N m i:ℂ)*
    (((x i).val:ℂ)-(c:ℂ)))

def actualPhysicalResidueEquiv432 (N:ℕ+):NativeSite N.val≃HistAlias N.val where
  toFun x i:=⟨(x i).val,ZMod.val_lt _⟩
  invFun a i:=(a i).val
  left_inv x:=by funext i; exact ZMod.natCast_zmod_val (x i)
  right_inv a:=by
    funext i
    apply Fin.ext
    exact ZMod.val_natCast_of_lt (a i).isLt

def actualPhysicalCenteredMeshIndex432 (N:ℕ+)(a:HistAlias N.val):LiftVector:=
  fun i=>((a i).val:ℤ)-(((N.val-1)/2:ℕ):ℤ)

theorem actualPhysicalCenteredMeshInBox432 (N:ℕ+)(a:HistAlias N.val):
    actualPhysicalMeshMomentum432 N (actualPhysicalCenteredMeshIndex432 N a)∈physicalMomentumBox:=by
  intro i
  have hL:0<(N.val:ℝ):=by exact_mod_cast N.pos
  have hmL:-(N.val:ℤ)≤2*actualPhysicalCenteredMeshIndex432 N a i:=by
    unfold actualPhysicalCenteredMeshIndex432
    omega
  have hmU:2*actualPhysicalCenteredMeshIndex432 N a i≤(N.val:ℤ):=by
    unfold actualPhysicalCenteredMeshIndex432
    have h:=(a i).isLt
    omega
  have h1:-(N.val:ℝ)≤2*(actualPhysicalCenteredMeshIndex432 N a i:ℝ):=by exact_mod_cast hmL
  have h2:2*(actualPhysicalCenteredMeshIndex432 N a i:ℝ)≤(N.val:ℝ):=by exact_mod_cast hmU
  unfold actualPhysicalMeshMomentum432
  constructor
  · apply (le_div_iff₀ hL).mpr
    nlinarith [mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]
  · apply (div_le_iff₀ hL).mpr
    nlinarith [mul_le_mul_of_nonneg_left h2 Real.pi_pos.le]

def actualPhysicalDFTWave432 (N:ℕ+)(a:HistAlias N.val)(x:NativeSite N.val):ℂ:=
  actualPhysicalCenteredMeshWave432 N (actualPhysicalCenteredMeshIndex432 N a)
    (((N.val-1)/2:ℕ):ℤ) x

theorem actualPhysicalDFTAliasPhase432 (N:ℕ+)(a:HistAlias N.val)(x:NativeSite N.val):
    actualPhysicalDFTWave432 N a x=
      actualAliasPhysicalPhase432 N.val 0 a (actualPhysicalResidueEquiv432 N x):=by
  unfold actualPhysicalDFTWave432 actualPhysicalCenteredMeshWave432 actualAliasPhysicalPhase432
  rw [←Complex.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hN:(N.val:ℂ)≠0:=by exact_mod_cast N.pos.ne'
  unfold actualPhysicalMeshMomentum432 actualPhysicalCenteredMeshIndex432 histAliasMomentum
    actualPhysicalResidueEquiv432
  push_cast
  simp only [Pi.zero_apply,Equiv.coe_fn_mk,Fin.val_mk]
  have hc : (((N.val-1:ℕ):ℤ)/(2:ℤ))=(((N.val-1)/2:ℕ):ℤ) :=
    (Int.natCast_ediv (N.val-1) 2).symm
  have hC : ((((N.val-1:ℕ):ℤ)/(2:ℤ):ℤ):ℂ)=(((N.val-1)/2:ℕ):ℂ):=by
    simpa only [Int.cast_natCast] using congrArg (fun z:ℤ=>(z:ℂ)) hc
  rw [hC]
  field_simp [hN] <;> ring

theorem actualAliasPhaseZeroSymm432 (L:ℕ)(a b:HistAlias L):
    actualAliasPhysicalPhase432 L 0 a b=actualAliasPhysicalPhase432 L 0 b a:=by
  unfold actualAliasPhysicalPhase432
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  unfold histAliasMomentum
  simp only [Pi.zero_apply,zero_add]
  ring

theorem actualPhysicalDFTColumnOrthogonality432 (N:ℕ+)(x y:NativeSite N.val):
    (∑a:HistAlias N.val,actualPhysicalDFTWave432 N a x*
      (actualPhysicalDFTWave432 N a y)⁻¹)=if x=y then (N.val:ℂ)^4 else 0:=by
  simp_rw [actualPhysicalDFTAliasPhase432,actualAliasPhaseZeroSymm432 N.val _ (actualPhysicalResidueEquiv432 N x),
    actualAliasPhaseZeroSymm432 N.val _ (actualPhysicalResidueEquiv432 N y)]
  rw [actualAliasPhysicalOrthogonality432 N.val N.pos 0]
  by_cases h:x=y
  · subst y; simp
  · simp [h,fun he=>h ((actualPhysicalResidueEquiv432 N).injective he)]

theorem actualPhysicalDFTExactInversion432 (N:ℕ+)(F:NativeSite N.val→ℂ)(x:NativeSite N.val):
    (1/(N.val:ℂ)^4)*
      ∑a:HistAlias N.val,actualPhysicalDFTWave432 N a x*
        ∑y:NativeSite N.val,(actualPhysicalDFTWave432 N a y)⁻¹*F y=F x:=by
  have hN:(N.val:ℂ)≠0:=by exact_mod_cast N.pos.ne'
  have he:(∑a:HistAlias N.val,actualPhysicalDFTWave432 N a x*
      ∑y:NativeSite N.val,(actualPhysicalDFTWave432 N a y)⁻¹*F y)=
      ∑y:NativeSite N.val,(∑a:HistAlias N.val,actualPhysicalDFTWave432 N a x*
        (actualPhysicalDFTWave432 N a y)⁻¹)*F y:=by
    simp_rw [Finset.mul_sum,←mul_assoc,Finset.sum_mul]
    exact Finset.sum_comm
  rw [he]
  simp_rw [actualPhysicalDFTColumnOrthogonality432]
  have hsum:(∑y:NativeSite N.val,(if x=y then (N.val:ℂ)^4 else 0)*F y)=
      (N.val:ℂ)^4*F x:=by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  rw [hsum]
  field_simp [hN]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalDFTExactInversion432
