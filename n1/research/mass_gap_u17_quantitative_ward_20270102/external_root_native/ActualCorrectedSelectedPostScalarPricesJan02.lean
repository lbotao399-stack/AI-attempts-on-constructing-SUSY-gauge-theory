import ActualExplicitSelectedScalarRootRebindJan02
import ActualOccupiedCountableRootLog432
import ActualOldSelectedGraphScalarBasisPrice432

/-! Explicit physical scalar leaf prices from the actual candidate
measured R tensor and actual OLD unit Fourier metric. Translation
and H averages retained per numbered key. Parent and regional
shape reindex retain the original leaf price. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ActualExplicitCanonicalScalarBankJan02
open Step17Source.Occupied.ExplicitSelectedScalarRootRebindJan02
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}

def actualExplicitScalarAveragingPriceJan02 : ℝ :=
  1/((Fintype.card (Paper.Lattice N):ℝ)*(Fintype.card ActualStationaryHChannel:ℝ))

/-- Actual complete diagonal normalized color projection of one
numbered R occurrence, not an independently chosen root weight.
Each curvature component has magnitude at most one on SU2. -/
def actualExplicitRKeyPriceJan02(B:ActualStationaryScalarTensor N)
    (x:Paper.Lattice N)(p:AveragedScalarKey x):ℝ:=
  let u:=actualStationaryHSpatialInv p.2.1 p.1 x
  actualExplicitScalarAveragingPriceJan02 (N:=N) *
    ∑cs:Fin 2→Fin 3,‖(explicitScalarColorReality B) u p.2.2.1 cs‖

/-- Exact actual OLD unit coefficient from the genuine selected
key's shift and two planes, including 1/2 already in UnitCoeff.
The factor three pays the full actual diagonal color sum;
one may use the sharper vector Cauchy bound instead. -/
def actualExplicitJKeyPriceJan02
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
    (p:ActualStationaryFirstUnitKey):ℝ:=
  actualExplicitScalarAveragingPriceJan02 (N:=N) *
    (3*|actualOldStationaryHistoryUnitCoeff432 gaugeHs σ p.shift p.first p.second|)

/-- Conservative compact unit-pair price by the real full
component bounds of original SU2 based curvature. -/
theorem actualExplicitOldUnitPairPriceJan02
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
    (U:Paper.GaugeField N)(u:Paper.Lattice N)(p:ActualStationaryFirstUnitKey)
    (hL:∀c:Fin 3,‖actualStationaryBasedValue U u (actualStationaryFirstUnitLeft p) c‖≤1)
    (hR:∀c:Fin 3,‖actualStationaryBasedValue U u (actualStationaryFirstUnitRight p) c‖≤1):
    ‖actualOldStationaryHistoryUnitPairValue432 gaugeHs σ U u p‖≤
      3*|actualOldStationaryHistoryUnitCoeff432 gaugeHs σ p.shift p.first p.second|:=by
  unfold actualOldStationaryHistoryUnitPairValue432
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |actualOldStationaryHistoryUnitCoeff432 gaugeHs σ p.shift p.first p.second|*
      (∑c:Fin 3,‖actualStationaryBasedValue U u (actualStationaryFirstUnitLeft p) c*
        actualStationaryBasedValue U u (actualStationaryFirstUnitRight p) c‖):=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
    _ ≤ |actualOldStationaryHistoryUnitCoeff432 gaugeHs σ p.shift p.first p.second|*
      (∑c:Fin 3,(1:ℝ)):=by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply Finset.sum_le_sum
      intro c _
      rw [norm_mul]
      exact mul_le_one₀ (hL c) (norm_nonneg _) (hR c)
    _ = _ := by simp; ring

/-- Exact scalar coefficient envelope for the actual R bank's
original literal key. No independent normalized value or sign. -/
theorem actualExplicitRScalarPairPriceJan02
    (B:ActualStationaryScalarTensor N)(U:Paper.GaugeField N)
    (u:Paper.Lattice N)(p:ScalarOccurrenceKey u)
    (hCov:∀q:Fin 2,∀c:Fin 3,
      ‖(actualStationaryPaperCurvature
        (actualOccupiedPaperTransport U u (scalarOccurrence p q).route) c:ℂ)‖≤1):
    ‖scalarPairValue B U u p‖≤
      ∑cs:Fin 2→Fin 3,‖(explicitScalarColorReality B) u p.1 cs‖:=by
  unfold scalarPairValue
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro cs _
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  simp only [norm_prod]
  exact Finset.prod_le_one (fun _ _=>norm_nonneg _) (fun q _=>hCov q (cs q))

/-- Parent reindex and actual R−ufJ uses the original signed key
without a second translation average or an extra kinetic factor. -/
def actualExplicitIBankPriceJan02
    (B:ActualStationaryScalarTensor N)(U:Paper.GaugeField N)
    (keepR:Finset (ScalarRootKey N))(keepJ:Finset (UnitRootKey N))
    (cut:Paper.Lattice N)(stride:ℕ)(a:ℝ)
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
    (i j:Slot N)(p:(explicitIBank B U keepR keepJ cut stride a gaugeHs σ).Path i j):ℝ:=
  match p with
  | .inl k=>actualExplicitRKeyPriceJan02 B k.val.val.1 k.val.val.2
  | .inr k=>|candidateUf B|*actualExplicitJKeyPriceJan02 (N:=N) gaugeHs σ k.val.2.2.val.2

end
end Step17Source.Occupied.Marked
