import ActualOrdinaryA0PhysicalFineAliasExpansion432

/-! Actual fine physical lattice reindex to one coarse parent
and its literal L⁴ residues. This proves the alias inner-product
weight on the true physical carrier, not a normalized sample. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}

def actualA0FineResidue432 (step:ActualOrdinaryHistoryStep)(x:Paper.Lattice N):
    HistAlias step.L:=fun i=>⟨(x i).val%step.L,Nat.mod_lt _ step.hL⟩

def actualPhysicalFineCellEquiv432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val):Paper.Lattice N≃(Paper.Lattice M×HistAlias step.L) where
  toFun x:=(actualOrdinaryScalarParent step.L x,actualA0FineResidue432 step x)
  invFun y:=fun i=>((step.L*(y.1 i).val+(y.2 i).val:ℕ):ZMod N.val)
  left_inv x:=by
    funext i
    change ((step.L*(actualOrdinaryScalarParent (M:=M) step.L x i).val+
      (x i).val%step.L:ℕ):ZMod N.val)=x i
    rw [actualA0PhysicalParentVal432 step hNM x i,Nat.add_comm,Nat.mod_add_div,
      ZMod.natCast_zmod_val]
  right_inv y:=by
    ext
    · funext i
      have hy:(y.1 i).val<M.val:=ZMod.val_lt _
      have hr:(y.2 i).val<step.L:=(y.2 i).isLt
      have hlt:step.L*(y.1 i).val+(y.2 i).val<N.val:=by
        rw [hNM]
        have h:=Nat.mul_le_mul_left step.L (Nat.succ_le_of_lt hy)
        rw [Nat.mul_succ] at h
        omega
      unfold actualOrdinaryScalarParent
      rw [ZMod.val_natCast_of_lt hlt]
      have he:(step.L*(y.1 i).val+(y.2 i).val)/step.L=(y.1 i).val:=by
        rw [Nat.mul_comm step.L,Nat.mul_add_div step.hL,Nat.div_eq_of_lt hr,add_zero]
      rw [he,ZMod.natCast_zmod_val]
    · funext i
      apply Fin.ext
      have hy:(y.1 i).val<M.val:=ZMod.val_lt _
      have hr:(y.2 i).val<step.L:=(y.2 i).isLt
      have hlt:step.L*(y.1 i).val+(y.2 i).val<N.val:=by
        rw [hNM]
        have h:=Nat.mul_le_mul_left step.L (Nat.succ_le_of_lt hy)
        rw [Nat.mul_succ] at h
        omega
      change ((step.L*(y.1 i).val+(y.2 i).val:ℕ):ZMod N.val).val%step.L=(y.2 i).val
      rw [ZMod.val_natCast_of_lt hlt,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]

theorem actualA0PhysicalCellPhaseEq432 (step:ActualOrdinaryHistoryStep)
    (p:Momentum)(l:HistAlias step.L)(x:Paper.Lattice N):
    physicalCellPhase (physicalAliasMomentum step.L p l) (actualOrdinaryStationaryOffset step.L x)=
      actualAliasPhysicalPhase432 step.L (fun i=>(p i:ℂ)) l (actualA0FineResidue432 step x):=by
  unfold physicalCellPhase dotLift actualAliasPhysicalPhase432
  congr 1
  push_cast
  rw [show ∀i,(physicalAliasMomentum step.L p l i:ℂ)=
    histAliasMomentum step.L (fun i=>(p i:ℂ)) l i from by
    intro i; simp [physicalAliasMomentum,histAliasMomentum,Int.cast_sub]]
  apply Finset.sum_congr rfl
  intro i _
  simp [actualOrdinaryStationaryOffset,actualA0FineResidue432]

theorem actualPhysicalCenteredMeshWaveNonzero432 (n:ℕ+)(m:LiftVector)(c:ℤ)
    (x:Paper.Lattice n):actualPhysicalCenteredMeshWave432 n m c x≠0:=by
  unfold actualPhysicalCenteredMeshWave432
  exact Finset.prod_ne_zero_iff.mpr (fun _ _=>Complex.exp_ne_zero _)

theorem actualPhysicalCenteredMeshWaveConj432 (n:ℕ+)(m:LiftVector)(c:ℤ)
    (x:Paper.Lattice n):
    star (actualPhysicalCenteredMeshWave432 n m c x)=
      (actualPhysicalCenteredMeshWave432 n m c x)⁻¹:=by
  unfold actualPhysicalCenteredMeshWave432
  rw [map_prod,Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [←Complex.exp_conj,←Complex.exp_neg]
  congr 1
  simp [map_mul,map_sub,Complex.conj_I,Complex.conj_ofReal,Complex.conj_natCast,
    Complex.conj_intCast]
  ring

theorem actualA0FineAliasPairPhysical432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(m:LiftVector)(a b:HistAlias step.L)
    (x:Paper.Lattice N):
    actualPhysicalCenteredMeshWave432 N (actualA0FineMeshIndex432 M step m a)
      (((step.L-1)/2:ℕ):ℤ) x*
    (actualPhysicalCenteredMeshWave432 N (actualA0FineMeshIndex432 M step m b)
      (((step.L-1)/2:ℕ):ℤ) x)⁻¹=
    actualAliasPhysicalPhase432 step.L (fun i=>(actualPhysicalMeshMomentum432 M m i:ℂ))
      a (actualA0FineResidue432 step x)*
    (actualAliasPhysicalPhase432 step.L (fun i=>(actualPhysicalMeshMomentum432 M m i:ℂ))
      b (actualA0FineResidue432 step x))⁻¹:=by
  rw [actualA0FineAliasWave432 step hNM m a x,actualA0FineAliasWave432 step hNM m b x,
    actualA0PhysicalCellPhaseEq432,actualA0PhysicalCellPhaseEq432]
  have hn:=actualPhysicalCenteredMeshWaveNonzero432 M m 0 (actualOrdinaryScalarParent (M:=M) step.L x)
  simp only [mul_inv_rev]
  -- Cancel the one common actual coarse wave.
  rw [show ∀(A B:ℂ),actualPhysicalCenteredMeshWave432 M m 0
      (actualOrdinaryScalarParent (M:=M) step.L x)*A*
      (B* (actualPhysicalCenteredMeshWave432 M m 0
        (actualOrdinaryScalarParent (M:=M) step.L x))⁻¹)=A*B from by
      intro A B; field_simp [hn] <;> ring]

theorem actualA0FineAliasPhysicalOrthogonality432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(m:LiftVector)(a b:HistAlias step.L):
    (∑x:Paper.Lattice N,
      actualPhysicalCenteredMeshWave432 N (actualA0FineMeshIndex432 M step m a)
        (((step.L-1)/2:ℕ):ℤ) x*
      (actualPhysicalCenteredMeshWave432 N (actualA0FineMeshIndex432 M step m b)
        (((step.L-1)/2:ℕ):ℤ) x)⁻¹)=
      if a=b then (M.val:ℂ)^4*(step.L:ℂ)^4 else 0:=by
  classical
  simp_rw [actualA0FineAliasPairPhysical432 step hNM m a b]
  let E:=actualPhysicalFineCellEquiv432 (N:=N) (M:=M) step hNM
  let f:=fun r:HistAlias step.L=>
    actualAliasPhysicalPhase432 step.L (fun i=>(actualPhysicalMeshMomentum432 M m i:ℂ)) a r*
    (actualAliasPhysicalPhase432 step.L (fun i=>(actualPhysicalMeshMomentum432 M m i:ℂ)) b r)⁻¹
  have hsum:(∑x:Paper.Lattice N,f (actualA0FineResidue432 step x))=
      ∑y:Paper.Lattice M×HistAlias step.L,f y.2:=by
    exact Fintype.sum_equiv E _ _ (fun _=>rfl)
  change _=_
  rw [hsum,Fintype.sum_prod_type]
  simp_rw [actualAliasPhysicalOrthogonality432 step.L step.hL]
  by_cases h:a=b <;> simp [h,Paper.Lattice,Fintype.card_fun,nsmul_eq_mul]

/-- Literal Hermitian fine-wave inner product, true physical
volume without independent alias or site sampling. -/
theorem actualA0FineAliasInnerProduct432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(m:LiftVector)(a b:HistAlias step.L):
    (∑x:Paper.Lattice N,
      actualPhysicalCenteredMeshWave432 N (actualA0FineMeshIndex432 M step m a)
        (((step.L-1)/2:ℕ):ℤ) x*
      star (actualPhysicalCenteredMeshWave432 N (actualA0FineMeshIndex432 M step m b)
        (((step.L-1)/2:ℕ):ℤ) x))=
      if a=b then (M.val:ℂ)^4*(step.L:ℂ)^4 else 0:=by
  simp_rw [actualPhysicalCenteredMeshWaveConj432]
  exact actualA0FineAliasPhysicalOrthogonality432 step hNM m a b

theorem actualA0CoarseWaveNormInner432 (m:LiftVector):
    (∑y:Paper.Lattice M,actualPhysicalCenteredMeshWave432 M m 0 y*
      star (actualPhysicalCenteredMeshWave432 M m 0 y))=(M.val:ℂ)^4:=by
  simp_rw [actualPhysicalCenteredMeshWaveConj432,
    mul_inv_cancel₀ (actualPhysicalCenteredMeshWaveNonzero432 M m 0 _)]
  simp [Paper.Lattice,Fintype.card_fun]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0FineAliasPhysicalOrthogonality432
