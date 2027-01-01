import ActualOrdinaryJointCenteredStraightFromActual432
import ActualFirstHardTwoPhysicalMeshRead432

/-! Exact actual FIRST rooted soft predictor versus centered
straight row. The same physical rooted noise remains in the
stationary tree slice; only the pairing with transverse dual
currents removes the actual endpoint gradient. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

/-- Same literal actual patch, root and full ordered connector
roster. This is not equality of the full rooted/centered noises. -/
theorem actualFirstRootedStraightGradient432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (A:FirstStationaryPotential N):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryStationaryQ1 step data cutF A=
      actualOrdinaryJointStraightQ1_432 step data cutF A+
        actualPhysicalGradient432 (actualOrdinaryJointCenter1_432 step data cutF read A):=by
  dsimp only
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  have h:=actualOrdinaryJointCenteredStraightFromActual432 step hNM cutC cutF lift r0 σ
    hcover read A
  funext e
  have he:=congrFun h e
  change actualOrdinaryJointCenteredQ1_432 step data cutF read A e=
      actualOrdinaryJointStraightQ1_432 step data cutF A e at he
  unfold actualOrdinaryJointCenteredQ1_432 at he
  simp only [Pi.add_apply,actualPhysicalGradient432]
  linarith

/-- Literal periodic physical divergence for stored positive
coarse link current, the adjoint of the true forward gradient. -/
def actualFirstCoarseCurrentDivergence432 (j:FirstStationaryPotential M)
    (x:Paper.Lattice M)(c:Fin 3):ℝ:=
  ∑i:Fin 4,j ((x-Paper.unitStep i,i),c)-j ((x,i),c)

theorem actualFirstPhysicalGradientPair432 (j:FirstStationaryPotential M)
    (φ:Paper.Lattice M→Fin 3→ℝ):
    (∑e:(Paper.Lattice M×Fin 4)×Fin 3,j e*actualPhysicalGradient432 φ e)=
      ∑x:Paper.Lattice M,∑c:Fin 3,φ x c*actualFirstCoarseCurrentDivergence432 j x c:=by
  classical
  simp only [Fintype.sum_prod_type,actualPhysicalGradient432,actualFirstCoarseCurrentDivergence432]
  have hs (i:Fin 4)(c:Fin 3):
      (∑x:Paper.Lattice M,j ((x,i),c)*φ (x+Paper.unitStep i) c)=
      ∑x:Paper.Lattice M,j ((x-Paper.unitStep i,i),c)*φ x c:=by
    let E:=Equiv.addRight (Paper.unitStep (N:=M) i)
    have he:=E.sum_comp (fun x:Paper.Lattice M=>j ((x-Paper.unitStep i,i),c)*φ x c)
    simpa [E,add_sub_cancel_right] using he
  let f:=fun x:Paper.Lattice M=>fun i:Fin 4=>fun c:Fin 3=>
    j ((x,i),c)*(φ (x+Paper.unitStep i) c-φ x c)
  let g:=fun x:Paper.Lattice M=>fun i:Fin 4=>fun c:Fin 3=>
    φ x c*(j ((x-Paper.unitStep i,i),c)-j ((x,i),c))
  change (∑x:Paper.Lattice M,∑i:Fin 4,∑c:Fin 3,f x i c)=
    ∑x:Paper.Lattice M,∑c:Fin 3,φ x c*
      (∑i:Fin 4,j ((x-Paper.unitStep i,i),c)-j ((x,i),c))
  calc
    _=∑i:Fin 4,∑x:Paper.Lattice M,∑c:Fin 3,f x i c:=Finset.sum_comm
    _=∑i:Fin 4,∑c:Fin 3,∑x:Paper.Lattice M,f x i c:=by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _=∑i:Fin 4,∑c:Fin 3,∑x:Paper.Lattice M,g x i c:=by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro c _
      unfold f g
      simp_rw [mul_sub,Finset.sum_sub_distrib]
      rw [hs i c]
      simp_rw [mul_comm]
    _=∑c:Fin 3,∑i:Fin 4,∑x:Paper.Lattice M,g x i c:=Finset.sum_comm
    _=∑c:Fin 3,∑x:Paper.Lattice M,∑i:Fin 4,g x i c:=by
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm
    _=∑x:Paper.Lattice M,∑c:Fin 3,∑i:Fin 4,g x i c:=Finset.sum_comm
    _=_:=by
      unfold g
      simp_rw [Finset.mul_sum]

/-- Exact transverse dual pairing on the original real physical
current. The actual literal rooted noise at fixed B is unchanged;
this theorem is used only after selecting true divergence-free
coarse j in the Legendre/current calculation. -/
theorem actualFirstRootedStraightCurrentPair432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (A:FirstStationaryPotential N)(j:FirstStationaryPotential M)
    (hj:∀x c,actualFirstCoarseCurrentDivergence432 j x c=0):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    (∑e,j e*actualOrdinaryStationaryQ1 step data cutF A e)=
      ∑e,j e*actualOrdinaryJointStraightQ1_432 step data cutF A e:=by
  dsimp only
  rw [actualFirstRootedStraightGradient432 step hNM cutC cutF lift r0 σ hcover read A]
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  rw [actualFirstPhysicalGradientPair432]
  simp [hj]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstRootedStraightGradient432
#print axioms Step17Source.Occupied.Marked.actualFirstRootedStraightCurrentPair432
