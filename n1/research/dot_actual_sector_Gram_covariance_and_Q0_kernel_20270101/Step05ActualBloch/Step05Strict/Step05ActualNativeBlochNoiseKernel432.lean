import Step05ActualNativeBlochClosed432

/-! Actual flat centered stationary noise is the ordered J-fold
positive straight-line mean. This is the lifted Bloch kernel
test: if one phase differs from one, all vanishing curl/noise
directions are the same gauge primitive plus its centered frame
average, not a separately assumed coarse variable. -/
namespace Step17Source.Occupied.Marked
noncomputable section
open scoped BigOperators

def rawTopBlochLine432(a:RawTopBlochCochain432)(x:RawTopBlochCoord432)(j:Fin 4)(L:ℕ):ℂ:=
  ∑k∈Finset.range L,a (rawTopBlochShift432 x j k) j

theorem rawTopBlochGradientLine432(a:RawTopBlochCochain432)(q:RawTopBlochCoord432→ℂ)
    (hq:∀x j,a x j=q x-q (rawTopBlochShift432 x j 1))
    (x:RawTopBlochCoord432)(j:Fin 4)(L:ℕ):
    rawTopBlochLine432 a x j L=q x-q (rawTopBlochShift432 x j L):=by
  unfold rawTopBlochLine432
  induction L with
  | zero=>simp
  | succ L ih=>
    rw [Finset.sum_range_succ,ih,hq,rawTopBlochShiftAdd432]
    push_cast
    ring

def rawTopBlochSampleMean432 {D:Type}[Fintype D](offset:D→RawTopBlochCoord432)(q:RawTopBlochCoord432→ℂ):ℂ:=
  (∑d:D,q (offset d))/(Fintype.card D:ℂ)

def rawTopBlochCenteredLine432 {D:Type}[Fintype D](L:ℕ)(offset:D→RawTopBlochCoord432)
    (a:RawTopBlochCochain432)(j:Fin 4):ℂ:=
  (∑d:D,rawTopBlochLine432 a (offset d) j L)/(Fintype.card D:ℂ)

theorem rawTopBlochCenteredGradient432 {D:Type}[Fintype D](L:ℕ)(u:Fin 4→ℂ)(offset:D→RawTopBlochCoord432)
    (a:RawTopBlochCochain432)(q:RawTopBlochCoord432→ℂ)
    (hq:∀x j,a x j=q x-q (rawTopBlochShift432 x j 1))
    (hper:∀x i,q (rawTopBlochShift432 x i L)=u i*q x)(j:Fin 4):
    rawTopBlochCenteredLine432 L offset a j=(1-u j)*rawTopBlochSampleMean432 offset q:=by
  unfold rawTopBlochCenteredLine432 rawTopBlochSampleMean432
  simp_rw [rawTopBlochGradientLine432 a q hq,hper,Finset.sum_sub_distrib,←Finset.mul_sum]
  ring

theorem rawTopBlochNontrivialNoiseKernel432 {D:Type}[Fintype D](L:ℕ)(u:Fin 4→ℂ)(offset:D→RawTopBlochCoord432)
    (a:RawTopBlochCochain432)(χ:ℂ)
    (hc:rawTopBlochClosed432 a)(hper:rawTopBlochCharacter432 L u a)(hne:∃j,u j≠1)
    (hn:∀j,(1-u j)*χ+rawTopBlochCenteredLine432 L offset a j=0):
    ∃q:RawTopBlochCoord432→ℂ,
      (∀x j,a x j=q x-q (rawTopBlochShift432 x j 1))∧
      (∀x j,q (rawTopBlochShift432 x j L)=u j*q x)∧
      χ= -rawTopBlochSampleMean432 offset q:=by
  obtain ⟨q,hq,hqp⟩:=rawTopBlochClosedNontrivial432 L u a hc hper hne
  obtain ⟨j,hj⟩:=hne
  refine ⟨q,hq,hqp,?_⟩
  have hh:=hn j
  rw [rawTopBlochCenteredGradient432 L u offset a q hq hqp j,←mul_add] at hh
  have hz:χ+rawTopBlochSampleMean432 offset q=0:=
    (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hj.symm)
  linear_combination hz

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopBlochNontrivialNoiseKernel432
