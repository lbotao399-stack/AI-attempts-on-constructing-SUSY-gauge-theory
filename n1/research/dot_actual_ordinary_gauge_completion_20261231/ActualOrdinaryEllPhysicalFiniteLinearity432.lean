import ActualOrdinaryJointPhysicalGaugeRows432
import ActualOrdinaryJointPhysicalGaugeXMatrix432
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Exact actual cumulative ell cover coefficient summability
requirement, needed only to exchange literal signed infinite
row sum with finite columns. This is the actual physical Fourier
coefficient array, not an arbitrary linear row or selected inverse. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
variable {N:ℕ+}

def ActualOrdinaryEllCoverAbsSummable432 (gaugeHs:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants):Prop:=
  ∀p q:HistTwo,Summable (fun z:LiftVector=>
    |actualOrdinaryStationaryEllCoeff gaugeHs row z p q|)

/-- Uniform finite physical input coefficients need no additional
cover summability: bounded by their finite carrier ℓ1. -/
theorem actualOrdinaryEllPhysicalTermSummable432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (h:ActualOrdinaryEllCoverAbsSummable432 gaugeHs row)
    (F:ActualOrdinaryFineCurvature N)(e:Paper.Lattice N×HistTwo×Fin 3):
    Summable (fun z:LiftVector=>∑q:HistTwo,
      actualOrdinaryStationaryEllCoeff gaugeHs row z e.2.1 q*
        F (actualOrdinaryPeriodicLift e.1 z,q,e.2.2)):=by
  let B:=∑p:Paper.Lattice N×HistTwo×Fin 3,|F p|
  have hB (p:Paper.Lattice N×HistTwo×Fin 3):|F p|≤B:=
    Finset.single_le_sum (fun q _=>abs_nonneg (F q)) (Finset.mem_univ p)
  apply summable_sum
  intro q _
  apply Summable.of_norm_bounded ((h e.2.1 q).mul_right B)
  intro z
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)

/-- Exact linearity of the actual ell path-convolution row on the
finite physical field carrier. Absolute SUM is its true inherited
cover coefficient supplier, not a final signed norm hypothesis. -/
theorem actualOrdinaryEll0FiniteCombination432 {K:Type}[Fintype K]
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (h:ActualOrdinaryEllCoverAbsSummable432 gaugeHs row)
    (w:K→ℝ)(F:K→ActualOrdinaryFineCurvature N):
    actualOrdinaryStationaryEll0 gaugeHs row (fun e=>∑j:K,w j*F j e)=
      fun e=>∑j:K,w j*actualOrdinaryStationaryEll0 gaugeHs row (F j) e:=by
  funext e
  unfold actualOrdinaryStationaryEll0
  have hsum (z:LiftVector):
      ∑q:HistTwo,actualOrdinaryStationaryEllCoeff gaugeHs row z e.2.1 q*
        (∑j:K,w j*F j (actualOrdinaryPeriodicLift e.1 z,q,e.2.2))=
      ∑j:K,w j*(∑q:HistTwo,actualOrdinaryStationaryEllCoeff gaugeHs row z e.2.1 q*
        F j (actualOrdinaryPeriodicLift e.1 z,q,e.2.2)):=by
    simp_rw [Finset.mul_sum,mul_assoc,mul_left_comm]
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum]
  simp_rw [hsum]
  rw [tsum_sum]
  · simp_rw [tsum_mul_left]
  · intro j _
    exact (actualOrdinaryEllPhysicalTermSummable432 gaugeHs row h (F j) e).mul_left (w j)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryEll0FiniteCombination432
