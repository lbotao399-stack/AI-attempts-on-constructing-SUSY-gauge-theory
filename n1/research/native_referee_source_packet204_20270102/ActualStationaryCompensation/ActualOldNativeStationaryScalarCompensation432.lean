import ActualOldNativeStationaryUnitMoment432
/-! Original stationary scalar unit compensation. The physical Jcl
ordinary moment is computed by literal Fourier inversion of the
actual modified history metric. The measured Rout's common moment
is the original numerical tensor input, not a fitted Jcl moment.
This is the exact ordinary plane-sector subtraction; winding rows
are not assigned an ordinary pair moment. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
def actualOldNativeStationaryScalarRoutMoment432
    (R:LiftVector→HistTwo→HistTwo→ℝ)(i j:HistTwo):ℝ:=∑'z,R z i j
def actualOldNativeStationaryUf432(R:LiftVector→HistTwo→HistTwo→ℝ)(i0:HistTwo):ℝ:=
  2*actualOldNativeStationaryScalarRoutMoment432 R i0 i0
def actualOldNativeStationaryIoutCoeff432
    (steps:List ActualOrdinaryHistoryStep)(σ:ℝ)(R:LiftVector→HistTwo→HistTwo→ℝ)(i0:HistTwo)
    (z:LiftVector)(i j:HistTwo):ℝ:=
  R z i j-actualOldNativeStationaryUf432 R i0*actualOldNativeStationaryUnitCoeff432 steps σ z i j

/-- Original Iout=Rout−uf Jcl: exact zero ordinary pair moment.
The common diagonal moment and off-plane zero on the measured R
have to come from actual signed H-channel symmetry; the unit action
moment no longer needs any independent calibration callback. -/
theorem actualOldNativeStationaryIoutMomentZero432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hAd:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)
    (hκ:∀s∈steps,κmin≤s.κ)(σ:ℝ)(hσ:0≤σ)
    (R:LiftVector→HistTwo→HistTwo→ℝ)(i0:HistTwo)
    (hR:∀i j,Summable (fun z=>|R z i j|))
    (hSym:∀i j,actualOldNativeStationaryScalarRoutMoment432 R i j=
      if i=j then actualOldNativeStationaryScalarRoutMoment432 R i0 i0 else 0)
    (i j:HistTwo):
    Summable (fun z=>actualOldNativeStationaryIoutCoeff432 steps σ R i0 z i j) ∧
    (∑'z,actualOldNativeStationaryIoutCoeff432 steps σ R i0 z i j)=0:=by
  obtain ⟨hU,hM⟩:=actualOldNativeStationaryUnitMoment432 J steps hAd hJ κmin hmin hκ σ hσ i j
  have hRs:Summable (fun z=>R z i j):=(hR i j).of_abs
  have hUs:Summable (fun z=>actualOldNativeStationaryUnitCoeff432 steps σ z i j):=hU.of_abs
  have hUM:=hUs.mul_left (actualOldNativeStationaryUf432 R i0)
  refine ⟨hRs.sub hUM,?_⟩
  unfold actualOldNativeStationaryIoutCoeff432
  rw [hRs.tsum_sub hUM,tsum_mul_left,hM]
  change actualOldNativeStationaryScalarRoutMoment432 R i j-
    actualOldNativeStationaryUf432 R i0*(if i=j then 1/2 else 0)=_
  rw [hSym i j]
  unfold actualOldNativeStationaryUf432
  by_cases h:i=j <;> simp [h] <;> ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryIoutMomentZero432
