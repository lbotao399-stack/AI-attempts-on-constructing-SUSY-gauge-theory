import Step05ActualNativeA0AliasPairExpanded432

/-! Literal physical modal Schur value at the SAME original A0
stationary field: use the true fine stationary pairing with v=A0B
and centered frame zero, then the exact coarse residual identity.
This is the outgoing old bare curvature K, not just the normal
equation nor an independent minimizing field. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem rawTopNativeA0AliasStationaryValue432(S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(hp:∀i,(p i).im=0)
    (hk:∀l:HistAlias step.L,∀i,(histAliasMomentum step.L p l i).im=0)
    (hκ:step.κ≠0)(h:ActualA0PhysicalStationary432 S step p)(b:Fin 4→ℂ):
    let A:=actualA0AliasVector432 S step p b
    let R:=actualA0CoarseResidual432 S step p b
    (step.L:ℂ)^4*(∑l:HistAlias step.L,∑i:Fin 4,star (A l i)*
        (∑r:Fin 4,actualHistCurvatureK432 S (histAliasMomentum step.L p l) i r*A l r))+
      (step.κ:ℂ)*(∑i:Fin 4,star (R i)*R i)=
      ∑i:Fin 4,star (b i)*(∑j:Fin 4,actualHistCurvatureK432 (actualOrdinaryPoleStep S step) p i j*b j):=by
  intro A R
  have hv:=rawTopNativeA0AliasPairExpanded432 S step p hp hk hκ h b A 0
  have hsum(i:Fin 4):(∑l:HistAlias step.L,histFilter step.L step.J (histAliasMomentum step.L p l) i*A l i)-histQ p i*(0:ℂ)=R i+b i:=by
    unfold R actualA0CoarseResidual432 A
    ring
  simp_rw [hsum,star_add,add_mul,Finset.sum_add_distrib,mul_add] at hv
  have hk0:(step.κ:ℂ)≠0:=by exact_mod_cast hκ
  have hr(i:Fin 4):-(step.κ:ℂ)*R i=∑j:Fin 4,actualHistCurvatureK432 (actualOrdinaryPoleStep S step) p i j*b j:=by
    unfold R
    rw [actualA0CoarseResidualRead432 S step p h b i]
    field_simp [hk0]
    <;>ring
  calc
    _=-(step.κ:ℂ)*(∑i:Fin 4,star (b i)*R i):=by linear_combination hv
    _=∑i:Fin 4,star (b i)*(-(step.κ:ℂ)*R i):=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
    _=_:=by simp_rw [hr]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.rawTopNativeA0AliasStationaryValue432
