import ActualOrdinaryA0PhysicalMeshRead432
import ActualOrdinaryPhysicalMeshDFT432

/-! Exact actual coarse-wave to fine alias decomposition, with
literal centered physical parent and true finite fine character.
No fresh fine field or extra L⁴ on A0 coefficient. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}

def actualA0FineMeshIndex432 (M:ℕ+)(step:ActualOrdinaryHistoryStep)
    (m:LiftVector)(l:HistAlias step.L):LiftVector:=
  fun i=>m i+(M.val:ℤ)*(((l i).val:ℤ)-(((step.L-1)/2:ℕ):ℤ))

/-- Reciprocal coarse index shift of the actual fine alias does not
change the coarse centered wave with center zero. -/
theorem actualA0CoarseAliasWave432 (step:ActualOrdinaryHistoryStep)
    (m:LiftVector)(l:HistAlias step.L)(y:Paper.Lattice M):
    actualPhysicalCenteredMeshWave432 M (actualA0FineMeshIndex432 M step m l) 0 y=
      actualPhysicalCenteredMeshWave432 M m 0 y:=by
  unfold actualPhysicalCenteredMeshWave432
  apply Finset.prod_congr rfl
  intro i _
  have hM:(M.val:ℂ)≠0:=by exact_mod_cast M.pos.ne'
  have hPhase:Complex.I*(actualPhysicalMeshMomentum432 M (actualA0FineMeshIndex432 M step m l) i:ℂ)*
      (((y i).val:ℂ)-0)=
      Complex.I*(actualPhysicalMeshMomentum432 M m i:ℂ)*(((y i).val:ℂ)-0)+
      (((((l i).val:ℤ)-(((step.L-1)/2:ℕ):ℤ))*((y i).val:ℤ):ℤ):ℂ)*
        (2*Real.pi*Complex.I):=by
    unfold actualPhysicalMeshMomentum432 actualA0FineMeshIndex432
    push_cast
    field_simp [hM] <;> ring
  rw [hPhase,Complex.exp_add,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow,mul_one]

theorem actualA0FineMeshMomentumAlias432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(m:LiftVector)(l:HistAlias step.L):
    actualPhysicalMeshMomentum432 N (actualA0FineMeshIndex432 M step m l)=
      physicalAliasMomentum step.L (actualPhysicalMeshMomentum432 M m) l:=by
  funext i
  have hL:(step.L:ℝ)≠0:=by exact_mod_cast step.hL.ne'
  have hM:(M.val:ℝ)≠0:=by exact_mod_cast M.pos.ne'
  have hN:(N.val:ℝ)=(step.L:ℝ)*(M.val:ℝ):=by exact_mod_cast hNM
  unfold actualPhysicalMeshMomentum432 actualA0FineMeshIndex432 physicalAliasMomentum
  push_cast
  rw [hN]
  field_simp [hL,hM] <;> ring

/-- Odd ordinary L maps the true coarse closed fundamental box to
actual fine aliases still in the closed physical box. -/
theorem actualA0FineAliasMomentumInBox432 (step:ActualOrdinaryHistoryStep)
    (hOdd:step.L%2=1)(p:Momentum)(hp:p∈physicalMomentumBox)(l:HistAlias step.L):
    physicalAliasMomentum step.L p l∈physicalMomentumBox:=by
  intro i
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hPos:(l i).val<step.L:=(l i).isLt
  have hlow:-(step.L:ℤ)+1≤2*((l i).val-(((step.L-1)/2:ℕ):ℤ)):=by omega
  have hhigh:2*((l i).val-(((step.L-1)/2:ℕ):ℤ))≤(step.L:ℤ)-1:=by omega
  have hlo:(-(step.L:ℝ)+1)≤2*((l i).val-(((step.L-1)/2:ℕ):ℝ)):=by exact_mod_cast hlow
  have hhi:2*((l i).val-(((step.L-1)/2:ℕ):ℝ))≤(step.L:ℝ)-1:=by exact_mod_cast hhigh
  unfold physicalAliasMomentum
  push_cast
  constructor
  · apply (le_div_iff₀ hL).mpr
    nlinarith [(hp i).1,mul_le_mul_of_nonneg_left hlo Real.pi_pos.le]
  · apply (div_le_iff₀ hL).mpr
    nlinarith [(hp i).2,mul_le_mul_of_nonneg_left hhi Real.pi_pos.le]

theorem actualA0FineMeshInBox432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(hOdd:step.L%2=1)(m:LiftVector)
    (hM:actualPhysicalMeshMomentum432 M m∈physicalMomentumBox)(l:HistAlias step.L):
    actualPhysicalMeshMomentum432 N (actualA0FineMeshIndex432 M step m l)∈physicalMomentumBox:=by
  rw [actualA0FineMeshMomentumAlias432 step hNM]
  exact actualA0FineAliasMomentumInBox432 step hOdd _ hM l

theorem actualA0PhysicalParentVal432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(x:Paper.Lattice N)(i:Fin 4):
    (actualOrdinaryScalarParent (M:=M) step.L x i).val=(x i).val/step.L:=by
  have h:(x i).val<N.val:=ZMod.val_lt _
  have hlt:(x i).val/step.L<M.val:=
    (Nat.div_lt_iff_lt_mul step.hL).mpr (by simpa [hNM,mul_comm] using h)
  exact ZMod.val_natCast_of_lt hlt

theorem actualA0PhysicalCenteredCoord432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(x:Paper.Lattice N)(i:Fin 4):
    ((x i).val:ℤ)-(((step.L-1)/2:ℕ):ℤ)=
      (step.L:ℤ)*(((actualOrdinaryScalarParent (M:=M) step.L x i).val):ℤ)+
      actualOrdinaryStationaryOffset step.L x i:=by
  rw [actualA0PhysicalParentVal432 step hNM x i]
  unfold actualOrdinaryStationaryOffset
  have h:=Nat.mod_add_div (x i).val step.L
  omega

theorem actualA0FineAliasWave432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(m:LiftVector)(l:HistAlias step.L)(x:Paper.Lattice N):
    actualPhysicalCenteredMeshWave432 N (actualA0FineMeshIndex432 M step m l)
      (((step.L-1)/2:ℕ):ℤ) x=
    actualPhysicalCenteredMeshWave432 M m 0 (actualOrdinaryScalarParent (M:=M) step.L x)*
      physicalCellPhase (physicalAliasMomentum step.L (actualPhysicalMeshMomentum432 M m) l)
        (actualOrdinaryStationaryOffset step.L x):=by
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  unfold actualPhysicalCenteredMeshWave432 physicalCellPhase dotLift
  rw [actualA0FineMeshMomentumAlias432 step hNM]
  rw [←Complex.exp_sum]
  push_cast
  rw [Finset.mul_sum,Complex.exp_sum,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [←Complex.exp_add]
  have hcoord:((x i).val:ℂ)-(((step.L-1)/2:ℕ):ℂ)=
      (step.L:ℂ)*(((actualOrdinaryScalarParent (M:=M) step.L x i).val):ℂ)+
      (actualOrdinaryStationaryOffset step.L x i:ℂ):=by
    exact_mod_cast actualA0PhysicalCenteredCoord432 step hNM x i
  rw [hcoord]
  have hphase:
      Complex.I*(physicalAliasMomentum step.L (actualPhysicalMeshMomentum432 M m) l i:ℂ)*
        ((step.L:ℂ)*((actualOrdinaryScalarParent (M:=M) step.L x i).val:ℂ)+
          (actualOrdinaryStationaryOffset step.L x i:ℂ))=
      Complex.I*(actualPhysicalMeshMomentum432 M m i:ℂ)*
        (((actualOrdinaryScalarParent (M:=M) step.L x i).val:ℂ)-0)+
      Complex.I*((physicalAliasMomentum step.L (actualPhysicalMeshMomentum432 M m) l i:ℂ)*
        (actualOrdinaryStationaryOffset step.L x i:ℂ))+
      (((((l i).val:ℤ)-(((step.L-1)/2:ℕ):ℤ))*
        ((actualOrdinaryScalarParent (M:=M) step.L x i).val:ℤ):ℤ):ℂ)*(2*Real.pi*Complex.I):=by
    unfold physicalAliasMomentum
    push_cast
    field_simp [hL] <;> ring
  rw [hphase,Complex.exp_add,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow,mul_one]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0FineAliasWave432
