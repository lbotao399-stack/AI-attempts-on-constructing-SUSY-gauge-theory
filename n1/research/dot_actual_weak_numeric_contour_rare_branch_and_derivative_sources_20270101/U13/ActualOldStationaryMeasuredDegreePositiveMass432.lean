import ActualOldStationaryColorProjectedDegreePrice432
import ActualOldHistorySymmetricPositiveFullSign432

/-! Actual complete positive periodic measured G degree mass.
Underlying measured coefficient price M is the complete
original expanded axial-hit tensor coefficient sum, not
the signed graph sum. No offcap smallness is inferred.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualCountableColorPath
open scoped BigOperators ENNReal Matrix
noncomputable section
variable {N:ℕ+}{k:ℕ}{Read:Type}
local notation "I"=>SpinSite N
variable (inc:ActualStationaryAxisIncidence N)
variable (Key:I→I→Type)(decode:∀i j,Key i j→ActualStationaryGraphDegreeKey N k inc i j)
variable (U:Paper.GaugeField N)(B:ActualStationaryGraphTensor N k)
variable (r:ActualStationaryLink N→List Read)(stride:ℕ)(a:ℝ)
variable (hs:∀i j p,∀q:Fin k,|(actualStationarySelectedHit inc (decode i j p) q).sign|≤1)
local notation "P"=>actualStationaryPeriodicDegreeBank inc Key decode U (actualStationaryGraphColorAverage B) r stride a

def actualOldStationaryGeomMeasurePrice432(i j:I)(p:Key i j):ℝ≥0∞:=
  let q:=decode i j p
  ENNReal.ofReal (actualOldStationaryMeasuredAllColorPrice432 B i j q.endpoint q.arg*
    Real.exp(a*stride*actualStationaryGraphDegreeLength inc q))

def actualOldStationaryGeomMeasureEntry432(i j:I):ℝ≥0∞:=
  ∑'p:Key i j,actualOldStationaryGeomMeasurePrice432 inc Key decode B stride a i j p

theorem actualOldStationaryPeriodicDegreePositiveEntry432(i j:I)(c d:Fin 3):
    P.positiveEntryMass i j c d≤
      (3:ℝ≥0∞)^(k+1)*actualOldStationaryGeomMeasureEntry432 inc Key decode B stride a i j:=by
  unfold positiveEntryMass actualOldStationaryGeomMeasureEntry432
  rw [ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro p
  unfold pricedEntry actualOldStationaryGeomMeasurePrice432
  have h:=actualOldStationaryColorProjectedWeightedPrice_bound432 inc B U Key decode r stride a i j p c d (hs i j p)
  apply (ENNReal.ofReal_le_ofReal h).trans_eq
  unfold actualOldStationaryColorProjectedWeightedPrice432
  rw [mul_assoc,ENNReal.ofReal_mul (by positivity : 0≤(3:ℝ)^(k+1))]
  simp [ENNReal.ofReal_pow]

def actualOldStationaryGeomMeasureRow432(i:I):ℝ≥0∞:=
  ∑'j:I,actualOldStationaryGeomMeasureEntry432 inc Key decode B stride a i j
def actualOldStationaryGeomMeasureColumn432(j:I):ℝ≥0∞:=
  ∑'i:I,actualOldStationaryGeomMeasureEntry432 inc Key decode B stride a i j

theorem actualOldStationaryPeriodicDegreePositiveRow432(i:I)(c:Fin 3):
    P.positiveRowMass i c≤
      (3:ℝ≥0∞)^(k+2)*actualOldStationaryGeomMeasureRow432 inc Key decode B stride a i:=by
  unfold positiveRowMass
  calc
    _≤∑'j:I,∑'d:Fin 3,(3:ℝ≥0∞)^(k+1)*actualOldStationaryGeomMeasureEntry432 inc Key decode B stride a i j:=
      ENNReal.tsum_le_tsum (fun j=>ENNReal.tsum_le_tsum (fun d=>actualOldStationaryPeriodicDegreePositiveEntry432 inc Key decode U B r stride a hs i j c d))
    _=_:=by
      unfold actualOldStationaryGeomMeasureRow432
      simp only [tsum_fintype,Finset.sum_const,Fintype.card_fin,nsmul_eq_mul,pow_succ,ENNReal.tsum_mul_left]
      simp [mul_assoc,mul_comm,mul_left_comm]

theorem actualOldStationaryPeriodicDegreePositiveColumn432(j:I)(d:Fin 3):
    P.positiveColumnMass j d≤
      (3:ℝ≥0∞)^(k+2)*actualOldStationaryGeomMeasureColumn432 inc Key decode B stride a j:=by
  unfold positiveColumnMass
  calc
    _≤∑'i:I,∑'c:Fin 3,(3:ℝ≥0∞)^(k+1)*actualOldStationaryGeomMeasureEntry432 inc Key decode B stride a i j:=
      ENNReal.tsum_le_tsum (fun i=>ENNReal.tsum_le_tsum (fun c=>actualOldStationaryPeriodicDegreePositiveEntry432 inc Key decode U B r stride a hs i j c d))
    _=_:=by
      unfold actualOldStationaryGeomMeasureColumn432
      simp only [tsum_fintype,Finset.sum_const,Fintype.card_fin,nsmul_eq_mul,pow_succ,ENNReal.tsum_mul_left]
      simp [mul_assoc,mul_comm,mul_left_comm]

end Step17Source.Occupied.Marked
