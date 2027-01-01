import ActualOrdinaryA0RealPhysicalStationarity432

/-! Actual vector-level stationary physical fine and coarse rows
at literal actual A0 B, from already proved exact history alias
identities. No arbitrary test choice, no finite inverse refit. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

def actualA0AliasVector432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(b:Fin 4→ℂ)
    (l:HistAlias step.L)(i:Fin 4):ℂ:=
  ∑j:Fin 4,actualRegularA0Alias S step p l i j*b j

def actualA0CoarseResidual432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(b:Fin 4→ℂ)(i:Fin 4):ℂ:=
  (∑l:HistAlias step.L,histFilter step.L step.J (histAliasMomentum step.L p l) i*
    actualA0AliasVector432 S step p b l i)-b i

theorem actualA0CoarseResidualRead432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (h:ActualA0PhysicalStationary432 S step p)(b:Fin 4→ℂ)(i:Fin 4):
    actualA0CoarseResidual432 S step p b i=
      -(step.κ:ℂ)⁻¹*∑j:Fin 4,actualHistCurvatureK432 (actualOrdinaryPoleStep S step) p i j*b j:=by
  classical
  unfold actualA0CoarseResidual432 actualA0AliasVector432
  have he:(∑l:HistAlias step.L,histFilter step.L step.J (histAliasMomentum step.L p l) i*
      ∑j:Fin 4,actualRegularA0Alias S step p l i j*b j)=
      ∑j:Fin 4,(∑l:HistAlias step.L,histFilter step.L step.J
        (histAliasMomentum step.L p l) i*actualRegularA0Alias S step p l i j)*b j:=by
    simp_rw [Finset.mul_sum,←mul_assoc,Finset.sum_mul]
    exact Finset.sum_comm
  rw [he]
  have hs(j:Fin 4): (∑l:HistAlias step.L,histFilter step.L step.J
        (histAliasMomentum step.L p l) i*actualRegularA0Alias S step p l i j)=
        (if i=j then (1:ℂ) else 0)-(step.κ:ℂ)⁻¹*actualHistCurvatureK432 (actualOrdinaryPoleStep S step) p i j:=h.2.1 i j
  simp_rw [hs,sub_mul,Finset.sum_sub_distrib]
  have hi:(∑j:Fin 4,(if i=j then (1:ℂ) else 0)*b j)=b i:=by
    simp [ite_mul]
  rw [hi]
  simp only [mul_assoc,←Finset.mul_sum]
  ring

theorem actualA0FineVectorKernelRead432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (h:ActualA0PhysicalStationary432 S step p)(b:Fin 4→ℂ)
    (l:HistAlias step.L)(i:Fin 4):
    let k:=histAliasMomentum step.L p l
    (step.L:ℂ)^4*(∑r:Fin 4,actualHistCurvatureK432 S k i r*
      actualA0AliasVector432 S step p b l r)=
    histFilterStar step.L step.J k i*
      ∑j:Fin 4,actualHistCurvatureK432 (actualOrdinaryPoleStep S step) p i j*b j:=by
  let k:=histAliasMomentum step.L p l
  unfold actualA0AliasVector432
  have he:(∑r:Fin 4,actualHistCurvatureK432 S k i r*
      ∑j:Fin 4,actualRegularA0Alias S step p l r j*b j)=
      ∑j:Fin 4,(∑r:Fin 4,actualHistCurvatureK432 S k i r*
        actualRegularA0Alias S step p l r j)*b j:=by
    simp_rw [Finset.mul_sum,←mul_assoc,Finset.sum_mul]
    exact Finset.sum_comm
  change _=_
  rw [he,Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [←mul_assoc]
  have hj:(step.L:ℂ)^4*(∑r:Fin 4,actualHistCurvatureK432 S k i r*
      actualRegularA0Alias S step p l r j)=histFilterStar step.L step.J k i*
      actualHistCurvatureK432 (actualOrdinaryPoleStep S step) p i j:=h.1 l i j
  rw [hj]
  ring

/-- Exact full physical fine stationary gradient. L^4 occurs
once, from the physical per-coarse-cell fine inner product. -/
theorem actualA0FineVectorStationary432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hκ:step.κ≠0)(h:ActualA0PhysicalStationary432 S step p)(b:Fin 4→ℂ)
    (l:HistAlias step.L)(i:Fin 4):
    let k:=histAliasMomentum step.L p l
    (step.L:ℂ)^4*(∑r:Fin 4,actualHistCurvatureK432 S k i r*
      actualA0AliasVector432 S step p b l r)+
    (step.κ:ℂ)*histFilterStar step.L step.J k i*actualA0CoarseResidual432 S step p b i=0:=by
  let k:=histAliasMomentum step.L p l
  have hk:(step.κ:ℂ)≠0:=by exact_mod_cast hκ
  change _=_
  rw [actualA0FineVectorKernelRead432 S step p h b l i,
    actualA0CoarseResidualRead432 S step p h b i]
  field_simp [hk] <;> ring

/-- Exact coarse centered-frame derivative, not just fine
stationarity or a tree-only normal equation. -/
theorem actualA0CoarseFrameStationary432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (h:ActualA0PhysicalStationary432 S step p)(b:Fin 4→ℂ):
    (step.κ:ℂ)*(∑i:Fin 4,histQstar p i*actualA0CoarseResidual432 S step p b i)=0:=by
  simp_rw [actualA0CoarseResidualRead432 S step p h b]
  have he:(∑i:Fin 4,histQstar p i*
      (-(step.κ:ℂ)⁻¹*∑j:Fin 4,actualHistCurvatureK432 (actualOrdinaryPoleStep S step) p i j*b j))=
    -(step.κ:ℂ)⁻¹*∑j:Fin 4,(∑i:Fin 4,histQstar p i*
      actualHistCurvatureK432 (actualOrdinaryPoleStep S step) p i j)*b j:=by
    simp_rw [Finset.mul_sum,←mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  simp [h.2.2]

/-- The true sesquilinear physical stationary pairing against
arbitrary same-fiber fine and centered-frame variations. The
complex pairing is zero, hence real polarization is zero. -/
theorem actualA0StationaryFiberPair432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hκ:step.κ≠0)(h:ActualA0PhysicalStationary432 S step p)
    (b:Fin 4→ℂ)(v:HistAlias step.L→Fin 4→ℂ)(χ:ℂ):
    (∑l:HistAlias step.L,∑i:Fin 4,
      star (v l i)*((step.L:ℂ)^4*(∑r:Fin 4,
        actualHistCurvatureK432 S (histAliasMomentum step.L p l) i r*
          actualA0AliasVector432 S step p b l r)+
      (step.κ:ℂ)*histFilterStar step.L step.J (histAliasMomentum step.L p l) i*
        actualA0CoarseResidual432 S step p b i))-
      star χ*((step.κ:ℂ)*∑i:Fin 4,histQstar p i*
        actualA0CoarseResidual432 S step p b i)=0:=by
  simp [actualA0FineVectorStationary432 S step p hκ h b,
    actualA0CoarseFrameStationary432 S step p h b]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualA0StationaryFiberPair432
