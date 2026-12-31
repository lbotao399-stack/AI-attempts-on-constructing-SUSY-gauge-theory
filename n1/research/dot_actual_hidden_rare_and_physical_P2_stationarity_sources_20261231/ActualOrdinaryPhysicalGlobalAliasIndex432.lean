import ActualOrdinaryPhysicalFineCellOrthogonality432

/-! Complete actual finite coarse/fine alias index reindex. For odd
ordinary L every global fine Fourier index is a unique pair
(coarse centered index, actual centered alias). No coarse fiber
missing and no branch or negative representative duplicated. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}

def actualA0FineGlobalIndex432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(a:HistAlias M.val)(l:HistAlias step.L):HistAlias N.val:=
  fun i=>⟨M.val*(l i).val+(a i).val,by
    rw [hNM]
    have ha:(a i).val<M.val:=(a i).isLt
    have hl:(l i).val+1≤step.L:=Nat.succ_le_of_lt (l i).isLt
    have h:=Nat.mul_le_mul_left M.val hl
    rw [Nat.mul_succ] at h
    rw [mul_comm step.L]
    omega⟩

def actualA0FineGlobalIndexEquiv432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val):HistAlias M.val×HistAlias step.L≃HistAlias N.val where
  toFun p:=actualA0FineGlobalIndex432 step hNM p.1 p.2
  invFun c:=(
    fun i=>⟨(c i).val%M.val,Nat.mod_lt _ M.pos⟩,
    fun i=>⟨(c i).val/M.val,(Nat.div_lt_iff_lt_mul M.pos).mpr (by
      simpa [hNM] using (c i).isLt)⟩)
  left_inv p:=by
    ext
    · funext i
      apply Fin.ext
      change (M.val*(p.2 i).val+(p.1 i).val)%M.val=(p.1 i).val
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (p.1 i).isLt]
    · funext i
      apply Fin.ext
      change (M.val*(p.2 i).val+(p.1 i).val)/M.val=(p.2 i).val
      rw [Nat.mul_comm M.val,Nat.mul_add_div M.pos,Nat.div_eq_of_lt (p.1 i).isLt,add_zero]
  right_inv c:=by
    funext i
    apply Fin.ext
    change M.val*((c i).val/M.val)+(c i).val%M.val=(c i).val
    rw [Nat.add_comm,Nat.mod_add_div]

theorem actualA0OddCenteredWidth432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(hOdd:step.L%2=1):
    (N.val-1)/2=M.val*((step.L-1)/2)+(M.val-1)/2:=by
  have hL:step.L=2*((step.L-1)/2)+1:=by omega
  have hN:N.val=2*(M.val*((step.L-1)/2))+M.val:=by
    calc
      N.val=step.L*M.val:=hNM
      _=(2*((step.L-1)/2)+1)*M.val:=by nth_rw 1 [hL]
      _=_:=by ring
  omega

theorem actualA0FineGlobalIndexCentered432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(hOdd:step.L%2=1)
    (a:HistAlias M.val)(l:HistAlias step.L):
    actualPhysicalCenteredMeshIndex432 N (actualA0FineGlobalIndex432 step hNM a l)=
      actualA0FineMeshIndex432 M step (actualPhysicalCenteredMeshIndex432 M a) l:=by
  funext i
  unfold actualPhysicalCenteredMeshIndex432 actualA0FineGlobalIndex432 actualA0FineMeshIndex432
  rw [actualA0OddCenteredWidth432 step hNM hOdd]
  push_cast
  ring

theorem actualA0FineDFTWaveEq432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(hOdd:step.L%2=1)
    (a:HistAlias M.val)(l:HistAlias step.L)(x:Paper.Lattice N):
    actualPhysicalDFTWave432 N (actualA0FineGlobalIndex432 step hNM a l) x=
      actualPhysicalCenteredMeshWave432 N (actualA0FineMeshIndex432 M step
        (actualPhysicalCenteredMeshIndex432 M a) l) (((N.val-1)/2:ℕ):ℤ) x:=by
  unfold actualPhysicalDFTWave432
  rw [actualA0FineGlobalIndexCentered432 step hNM hOdd]

/-- Changing a global fine center to the actual current cell
center multiplies the mesh wave by one constant per mode. -/
theorem actualPhysicalMeshWaveCenterShift432 (n:ℕ+)(m:LiftVector)(c d:ℤ)
    (x:Paper.Lattice n):
    actualPhysicalCenteredMeshWave432 n m c x=
      Complex.exp (Complex.I*(∑i:Fin 4,(actualPhysicalMeshMomentum432 n m i:ℂ)*
        ((d-c:ℤ):ℂ)))*actualPhysicalCenteredMeshWave432 n m d x:=by
  unfold actualPhysicalCenteredMeshWave432
  rw [Finset.mul_sum,Complex.exp_sum,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Every true physical fine DFT mode is a constant times the
actual current centered alias wave at its unique coarse index. -/
theorem actualA0FineAliasSpanPointwise432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(hOdd:step.L%2=1)
    (b:HistAlias N.val):
    ∃a:HistAlias M.val,∃l:HistAlias step.L,∃s:ℂ,
      ∀x:Paper.Lattice N,actualPhysicalDFTWave432 N b x=
        s*actualPhysicalCenteredMeshWave432 N
          (actualA0FineMeshIndex432 M step (actualPhysicalCenteredMeshIndex432 M a) l)
          (((step.L-1)/2:ℕ):ℤ) x:=by
  let E:=actualA0FineGlobalIndexEquiv432 (N:=N) (M:=M) step hNM
  let a:=(E.symm b).1
  let l:=(E.symm b).2
  have he:actualA0FineGlobalIndex432 step hNM a l=b:=E.apply_symm_apply b
  let m:=actualA0FineMeshIndex432 M step (actualPhysicalCenteredMeshIndex432 M a) l
  let c:ℤ:=(((N.val-1)/2:ℕ):ℤ)
  let d:ℤ:=(((step.L-1)/2:ℕ):ℤ)
  refine ⟨a,l,Complex.exp (Complex.I*(∑i:Fin 4,(actualPhysicalMeshMomentum432 N m i:ℂ)*
      ((d-c:ℤ):ℂ))),?_⟩
  intro x
  rw [←he,actualA0FineDFTWaveEq432 step hNM hOdd]
  exact actualPhysicalMeshWaveCenterShift432 N m c d x

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0FineAliasSpanPointwise432
