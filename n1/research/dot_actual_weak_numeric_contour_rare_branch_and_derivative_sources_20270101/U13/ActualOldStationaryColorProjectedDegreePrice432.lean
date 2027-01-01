import ActualOldStationaryColorHaarCommonPrice432

/-! Literal measured periodic degree after original true
color Haar projection, before all H, realForm and AP.
Every retained curvature color and endpoint internal color
is accounted before abs. The underlying complete numerical
G tensor price remains the actual fixed-stage input.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{k:ℕ}{Read:Type}
variable (inc:ActualStationaryAxisIncidence N)
variable (B:ActualStationaryGraphTensor N k)
variable (U:Paper.GaugeField N)
variable {i j:SpinSite N}(p:ActualStationaryGraphDegreeKey N k inc i j)

theorem actualOldStationaryColorProjectedPeriodicPrice432(c d:Fin 3)
    (hs:∀q:Fin k,|(actualStationarySelectedHit inc p q).sign|≤1):
    ‖actualStationaryPeriodicDegreeCoeff inc U (actualStationaryGraphColorAverage B) p c d‖≤
      (3:ℝ)^(k+1)*actualOldStationaryMeasuredAllColorPrice432 B i j p.endpoint p.arg:=by
  let Q:=actualOldStationaryMeasuredAllColorPrice432 B i j p.endpoint p.arg
  have h:=actualOldStationaryPeriodicDegreeMeasuredPrice_bound432 inc
    (actualStationaryGraphColorAverage B) p U c d hs
  apply h.trans
  unfold actualOldStationaryDegreeMeasuredPrice432
  calc
    _≤∑cs:Fin k→Fin 3,∑e:Fin 3,Q:=
      Finset.sum_le_sum (fun cs _=>Finset.sum_le_sum (fun e _=>
        actualOldStationaryColorAverageCommonBound432 B i j p.endpoint p.arg cs c e))
    _=_:=by simp [Q,Fintype.card_fun,pow_succ,mul_assoc,mul_comm,mul_left_comm]

def actualOldStationaryColorProjectedWeightedPrice432
    (stride:ℕ)(a:ℝ):ℝ:=
  (3:ℝ)^(k+1)*actualOldStationaryMeasuredAllColorPrice432 B i j p.endpoint p.arg*
    Real.exp (a*stride*actualStationaryGraphDegreeLength inc p)

theorem actualOldStationaryColorProjectedWeightedPrice_bound432
    (Key:SpinSite N→SpinSite N→Type)
    (decode:∀i j,Key i j→ActualStationaryGraphDegreeKey N k inc i j)
    (r:ActualStationaryLink N→List Read)(stride:ℕ)(a:ℝ)
    (u v:SpinSite N)(q:Key u v)(c d:Fin 3)
    (hs:∀l:Fin k,|(actualStationarySelectedHit inc (decode u v q) l).sign|≤1):
    let A:=actualStationaryPeriodicDegreeBank inc Key decode U (actualStationaryGraphColorAverage B) r stride a
    ‖A.coeff u v q c d‖*A.weight u v q≤
      actualOldStationaryColorProjectedWeightedPrice432 inc B (decode u v q) stride a:=by
  intro A
  exact mul_le_mul_of_nonneg_right
    (actualOldStationaryColorProjectedPeriodicPrice432 inc B U (decode u v q) c d hs) (Real.exp_pos _).le

end
end Step17Source.Occupied.Marked
