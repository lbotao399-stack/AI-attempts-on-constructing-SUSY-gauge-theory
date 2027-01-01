import ActualOldHistoryPhysicalBand432

/-! Literal full spin-block regrouping for the OLD cumulative
physical projection. The physical spin lift need not permute
the four intermediate coordinate labels. Keep the actual
geometric route pair, sum all true intermediate spin labels
before asserting signed covariance. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}
variable (hs:List ActualSmoothOccupiedStep)(U:Paper.GaugeField N)(cut:Paper.Lattice N)
variable (η K:ℝ)

def actualOldHistorySpinFourierMatrix432(z:LiftVector):Matrix (Fin 4) (Fin 4) ℂ:=
  fun α β=>actualOldHistoryBandFourier432 hs z α β

def actualOldHistoryGeometricErrorCoeff432(x y:SpinSite N)(p:ActualOccupiedTwoBandPaths):ActualColorBlock:=
  if actualOccupiedPaperRouteEnd x.1 (actualBandJoinedRoute p)=y.1 then
    ((actualOldHistorySpinFourierMatrix432 hs p.1.1*
      actualOldHistorySpinFourierMatrix432 hs p.2.1) x.2 y.2/(24:ℂ)^2*
      actualOccupiedPaperAP cut x.1 (actualBandJoinedRoute p)) •
      actualBandCappedDifference U x.1 η K p
  else 0

theorem actualOldHistoryGeometricErrorCoeff_sum432(x y:SpinSite N)(p:ActualOccupiedTwoBandPaths):
    (∑s:Fin 4,actualOldHistoryBandErrorCoeff432 hs U cut η K x y (p,s))=
      actualOldHistoryGeometricErrorCoeff432 hs U cut η K x y p:=by
  classical
  ext c d
  by_cases h:actualOccupiedPaperRouteEnd x.1 (actualBandJoinedRoute p)=y.1
  · simp only [actualOldHistoryBandErrorCoeff432,actualOldHistoryGeometricErrorCoeff432,
      h,if_true,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Matrix.mul_apply,
      actualOldHistorySpinFourierMatrix432,div_eq_mul_inv]
    simp_rw [mul_assoc]
    rw [Finset.sum_mul]
    congr 1
    rw [Finset.sum_mul]
    congr 1
    rw [Finset.sum_mul]
  · simp [actualOldHistoryBandErrorCoeff432,actualOldHistoryGeometricErrorCoeff432,h]

/-- Spin covariance with improper sign squared, on every
fixed physical pair of route lifts. R is the actual spin
frame; unitarity gives the exact intermediate sum, not an
independent numerical path reweighting. -/
theorem actualOldHistoryGeometricSpinProductMove432
    (R:Matrix (Fin 4) (Fin 4) ℂ)(eps:ℂ)(heps:eps^2=1)
    (hR:star R*R=1)
    (F G F' G':Matrix (Fin 4) (Fin 4) ℂ)
    (hF:F'=eps • (R*F*star R))(hG:G'=eps • (R*G*star R)):
    F'*G'=R*(F*G)*star R:=by
  rw [hF,hG,Matrix.smul_mul,Matrix.mul_smul,smul_smul,←pow_two,heps,one_smul]
  calc
    (R*F*star R)*(R*G*star R)=
      R*F*(star R*R)*G*star R:=by noncomm_ring
    _=R*(F*G)*star R:=by rw [hR,mul_one,mul_assoc]

/-- Saturated finite keep of a real chosen geometric pair
roster, keeping every actual intermediate spin coordinate.
This is a legal new finite approximation family, with
previously proved full positive tail control; it is NOT
claimed equal to arbitrary earlier unsaturated finite keep. -/
def actualOldHistoryGeometricPairKeep432(p:Finset ActualOccupiedTwoBandPaths):
    Finset (ActualOccupiedTwoBandPaths×Fin 4):=p.product Finset.univ

theorem actualOldHistoryGeometricPairKeep_mem432
    (p:Finset ActualOccupiedTwoBandPaths)(q:ActualOccupiedTwoBandPaths×Fin 4):
    q∈actualOldHistoryGeometricPairKeep432 p↔q.1∈p:=by
  simp [actualOldHistoryGeometricPairKeep432]

theorem actualOldHistoryGeometricPairKeep_sum432
    (p:Finset ActualOccupiedTwoBandPaths)(x y:SpinSite N):
    (∑q∈actualOldHistoryGeometricPairKeep432 p,
      actualOldHistoryBandErrorCoeff432 hs U cut η K x y q)=
    ∑q∈p,actualOldHistoryGeometricErrorCoeff432 hs U cut η K x y q:=by
  classical
  rw [actualOldHistoryGeometricPairKeep432,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro q _
  exact actualOldHistoryGeometricErrorCoeff_sum432 hs U cut η K x y q

end
end Step17Source.Occupied.Marked
