import ActualOrdinaryPhysicalCurlMesh432
import ActualOrdinaryJointConnectorLift432
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Literal ordinary J-fold actual sample Fourier sum and true
straight physical connector on a mesh mode. The physical root
is L*y+c_L; every ordered box tuple remains in the sample sum. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualPhysicalBoxPhase432 (L:ℕ)(p:HistMomentum)(r:HistAlias L):ℂ:=
  Complex.exp (Complex.I*∑i:Fin 4,p i*((r i).val-(((L-1)/2:ℕ):ℂ)))

theorem actualPhysicalBoxFullSum432 (L:ℕ)(hL:0<L)(p:HistMomentum):
    (∑r:HistAlias L,actualPhysicalBoxPhase432 L p r)=(L:ℂ)^4*histBox L p:=by
  unfold actualPhysicalBoxPhase432
  simp_rw [Finset.mul_sum,Complex.exp_sum]
  rw [←Fintype.piFinset_univ,Finset.sum_prod_piFinset]
  unfold histBox
  have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  rw [Finset.prod_div_distrib]
  simp only [Finset.card_univ,Fintype.card_fin,Finset.prod_const]
  field_simp [hLc] <;> ring

theorem actualPhysicalOrderedBoxPhase432 (L J:ℕ)(p:HistMomentum)
    (d:ActualFirstVariableOffsetChoice L J):
    Complex.exp (Complex.I*∑i:Fin 4,p i*(actualFirstVariableOffset L J d i:ℂ))=
      ∏j:Fin J,actualPhysicalBoxPhase432 L p (d j):=by
  unfold actualPhysicalBoxPhase432 actualFirstVariableOffset
  rw [←Complex.exp_sum]
  congr 1
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum]

theorem actualPhysicalOrderedBoxMean432 (L J:ℕ)(hL:0<L)(p:HistMomentum):
    (1/(L:ℂ)^(4*J))*
      (∑d:ActualFirstVariableOffsetChoice L J,
        Complex.exp (Complex.I*∑i:Fin 4,p i*(actualFirstVariableOffset L J d i:ℂ)))=
      histBox L p^J:=by
  simp_rw [actualPhysicalOrderedBoxPhase432]
  rw [←Fintype.piFinset_univ,Finset.sum_prod_piFinset,actualPhysicalBoxFullSum432 L hL]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,←pow_mul]
  have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  field_simp [hLc]

theorem actualPhysicalMeshRootPhase432 (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (m:LiftVector)(y:Paper.Lattice M):
    actualPhysicalCenteredMeshWave432 N m (((L-1)/2:ℕ):ℤ) (actualSmoothRoot L y)=
      actualPhysicalCenteredMeshWave432 M m 0 y:=by
  unfold actualPhysicalCenteredMeshWave432
  apply Finset.prod_congr rfl
  intro i _
  have hx:L*(y i).val+(L-1)/2<N.val:=by
    rw [hNM]
    have h1:(y i).val+1≤M.val:=Nat.succ_le_of_lt (ZMod.val_lt _)
    have h2:=Nat.mul_le_mul_left L h1
    have hc:(L-1)/2<L:=by omega
    simp only [Nat.mul_add,Nat.mul_one] at h2
    omega
  have hval:(actualSmoothRoot (N:=N) L y i).val=L*(y i).val+(L-1)/2:=
    ZMod.val_natCast_of_lt hx
  rw [hval]
  congr 1
  have hN:(N.val:ℂ)≠0:=by exact_mod_cast N.pos.ne'
  have hM:(M.val:ℂ)≠0:=by exact_mod_cast M.pos.ne'
  unfold actualPhysicalMeshMomentum432
  push_cast
  have hNc:(N.val:ℂ)=(L:ℂ)*(M.val:ℂ):=by exact_mod_cast hNM
  rw [hNc]
  have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  field_simp [hLc,hM] <;> ring

def actualOrdinaryComplexStraightQ1432
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:actualPhysicalComplexPotential432 N):
    actualPhysicalComplexPotential432 M:=
  fun e=>(1/(step.L:ℂ)^(4*step.J))*
    ∑ d:ActualFirstVariableOffsetChoice step.L step.J,
      ∑ r∈Finset.range step.L,
        A ((actualOrdinaryJointConnectorPoint432
          (actualOrdinaryJointConnectorStart432 step data cutF e.1 d) e.1.2 r,e.1.2),e.2)

theorem actualOrdinaryComplexStraightQ1Real432
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential N)(e:ActualStationaryLink M×Fin 3):
    actualOrdinaryComplexStraightQ1432 step data cutF (fun x=>(A x:ℂ)) e=
      (actualOrdinaryJointStraightQ1_432 step data cutF A e:ℂ):=by
  unfold actualOrdinaryComplexStraightQ1432 actualOrdinaryJointStraightQ1_432
  push_cast
  rfl

theorem actualOrdinaryComplexStraightQ1Mesh432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (m:LiftVector)(v:Fin 4×Fin 3→ℂ)(e:ActualStationaryLink M×Fin 3):
    let p:=fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ)
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryComplexStraightQ1432 step data cutF
      (fun a=>actualPhysicalCenteredMeshWave432 N m (((step.L-1)/2:ℕ):ℤ) a.1.1*
        v (a.1.2,a.2)) e=
      actualPhysicalCenteredMeshWave432 M m 0 e.1.1*histFilter step.L step.J p e.1.2*
        v (e.1.2,e.2):=by
  dsimp only
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  let p:=fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ)
  let c:ℤ:=(((step.L-1)/2:ℕ):ℤ)
  let W:=actualPhysicalCenteredMeshWave432 M m 0 e.1.1
  let i:=e.1.2
  have hTerm (d:ActualFirstVariableOffsetChoice step.L step.J)(r:ℕ):
      actualPhysicalCenteredMeshWave432 N m c
        (actualOrdinaryJointConnectorPoint432
          (actualOrdinaryJointConnectorStart432 step data cutF e.1 d) i r)=
      W*Complex.exp (Complex.I*∑j:Fin 4,p j*(actualFirstVariableOffset step.L step.J d j:ℂ))*
        Complex.exp (Complex.I*(r:ℂ)*p i):=by
    have he:actualOrdinaryJointConnectorPoint432
        (actualOrdinaryJointConnectorStart432 step data cutF e.1 d) i r=
      actualOrdinaryPeriodicLift (actualOrdinaryJointConnectorStart432 step data cutF e.1 d)
        (Pi.single i (r:ℤ)):=by
      funext j
      by_cases h:j=i <;> simp [actualOrdinaryJointConnectorPoint432,actualOrdinaryPeriodicLift,Pi.single_apply,h]
    rw [he,actualPhysicalCenteredMeshWaveShift432]
    rw [show actualOrdinaryJointConnectorStart432 step data cutF e.1 d=
        actualOrdinaryPeriodicLift (actualSmoothRoot step.L e.1.1)
          (actualFirstVariableOffset step.L step.J d) from
      actualOrdinaryConnectorStartLift432 step hNM cutC cutF lift r0 σ hcover e.1 d]
    rw [actualPhysicalCenteredMeshWaveShift432,actualPhysicalMeshRootPhase432 step.L step.hL hNM]
    unfold W p dotLift
    push_cast
    simp [Pi.single_apply] <;> ring_nf
  let E:=fun d:ActualFirstVariableOffsetChoice step.L step.J=>
    Complex.exp (Complex.I*∑j:Fin 4,p j*(actualFirstVariableOffset step.L step.J d j:ℂ))
  let v0:=v (i,e.2)
  have hLine:(∑r∈Finset.range step.L,Complex.exp (Complex.I*(r:ℂ)*p i))=
      histLine step.L p i:=by
    unfold histLine
    rw [Fin.sum_univ_eq_sum_range]
  have hInner (d:ActualFirstVariableOffsetChoice step.L step.J):
      (∑r∈Finset.range step.L,
        actualPhysicalCenteredMeshWave432 N m c
          (actualOrdinaryJointConnectorPoint432
            (actualOrdinaryJointConnectorStart432 step data cutF e.1 d) i r)*v0)=
      W*E d*histLine step.L p i*v0:=by
    simp_rw [hTerm]
    rw [←Finset.sum_mul,←Finset.mul_sum,hLine]
    rfl
  unfold actualOrdinaryComplexStraightQ1432
  change (1/(step.L:ℂ)^(4*step.J))*
    (∑d:ActualFirstVariableOffsetChoice step.L step.J,
      ∑r∈Finset.range step.L,actualPhysicalCenteredMeshWave432 N m c
        (actualOrdinaryJointConnectorPoint432
          (actualOrdinaryJointConnectorStart432 step data cutF e.1 d) i r)*v0)=_
  simp_rw [hInner]
  rw [←Finset.sum_mul,←Finset.sum_mul,←Finset.mul_sum]
  change (1/(step.L:ℂ)^(4*step.J))*
      (W*(∑d:ActualFirstVariableOffsetChoice step.L step.J,E d)*histLine step.L p i*v0)=
    W*histFilter step.L step.J p i*v0
  unfold histFilter
  have hMean:=actualPhysicalOrderedBoxMean432 step.L step.J step.hL p
  change (1/(step.L:ℂ)^(4*step.J))*(∑d:ActualFirstVariableOffsetChoice step.L step.J,E d)=
      histBox step.L p^step.J at hMean
  linear_combination (W*histLine step.L p i*v0)*hMean

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryComplexStraightQ1Mesh432
