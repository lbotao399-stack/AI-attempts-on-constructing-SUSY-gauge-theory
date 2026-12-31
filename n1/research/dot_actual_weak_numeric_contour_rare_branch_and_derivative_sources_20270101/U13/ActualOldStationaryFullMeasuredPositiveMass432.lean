import ActualOldStationaryMeasuredDegreePositiveMass432
import ActualOldHistoryPhysicalAPColorPrice432

/-! Actual final stationary measured graph degree row/column
positive path envelope, including realForm, improper adjoint,
spin-spatial H action, normalized translation/H sum and
one physical AP phase. True underlying measured expanded
axial label price remains explicit. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualCountableColorPath
open scoped BigOperators ENNReal Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}
local notation "I"=>SpinSite N
variable (A:ActualCountableColorPath I I Read)(b:ℝ≥0∞)
variable (hRow:∀i c,A.positiveRowMass i c≤b)(hCol:∀j d,A.positiveColumnMass j d≤b)
variable (hReal:∀s t,‖Paper.realForm s t‖≤1)
variable (h:ActualStationaryHChannel)(t:Paper.Lattice N)
variable (hPin:∀s u,‖actualStationaryHPin h s u‖≤1)

theorem actualOldStationaryChannelRowPrice432(i:I)(c:Fin 3):
    (actualStationaryGraphChannelPush h t A).positiveRowMass i c≤136*b:=by
  let T:=actualStationarySpinRealityAverage A
  let C:=ENNReal.ofReal (1/2:ℝ)*(b+16*b)
  have hr:∀i c,T.positiveRowMass i c≤C:=actualOldSpinRealityAverageCompleteRow432 A b hRow hReal
  have hc:∀j d,T.positiveColumnMass j d≤C:=actualOldSpinRealityAverageCompleteColumn432 A b hCol hReal
  unfold actualStationaryGraphChannelPush
  by_cases hi:actualStationaryHImproper h
  · rw [if_pos hi]
    have h' :∀i c,(T.adj.scale (-1)).positiveRowMass i c≤C:=by
      intro i c
      rw [positiveRowMass_scale,actualOldPathAdjPositiveRowEq432]
      simpa using hc i c
    exact (actualOldSpinPushCompleteRowPrice432 (T.adj.scale (-1))
      (actualOldStationarySpatialEquiv432 h t) _ (actualOldSpinSpatialPositiveEntry432 _ h t hPin) C h' i c).trans_eq
        (by unfold C;norm_num;ring)
  · rw [if_neg hi]
    exact (actualOldSpinPushCompleteRowPrice432 T (actualOldStationarySpatialEquiv432 h t) _
      (actualOldSpinSpatialPositiveEntry432 T h t hPin) C hr i c).trans_eq
        (by unfold C;norm_num;ring)

theorem actualOldStationaryChannelColumnPrice432(j:I)(d:Fin 3):
    (actualStationaryGraphChannelPush h t A).positiveColumnMass j d≤136*b:=by
  let T:=actualStationarySpinRealityAverage A
  let C:=ENNReal.ofReal (1/2:ℝ)*(b+16*b)
  have hr:∀i c,T.positiveRowMass i c≤C:=actualOldSpinRealityAverageCompleteRow432 A b hRow hReal
  have hc:∀j d,T.positiveColumnMass j d≤C:=actualOldSpinRealityAverageCompleteColumn432 A b hCol hReal
  unfold actualStationaryGraphChannelPush
  by_cases hi:actualStationaryHImproper h
  · rw [if_pos hi]
    have h' :∀j d,(T.adj.scale (-1)).positiveColumnMass j d≤C:=by
      intro j d
      rw [positiveColumnMass_scale,actualOldPathAdjPositiveColumnEq432]
      simpa using hr j d
    exact (actualOldSpinPushCompleteColumnPrice432 (T.adj.scale (-1))
      (actualOldStationarySpatialEquiv432 h t) _ (actualOldSpinSpatialPositiveEntry432 _ h t hPin) C h' j d).trans_eq
        (by unfold C;norm_num;ring)
  · rw [if_neg hi]
    exact (actualOldSpinPushCompleteColumnPrice432 T (actualOldStationarySpatialEquiv432 h t) _
      (actualOldSpinSpatialPositiveEntry432 T h t hPin) C hc j d).trans_eq
        (by unfold C;norm_num;ring)

variable {k:ℕ}
variable (inc:ActualStationaryAxisIncidence N)
variable (Key:I→I→Type)(decode:∀i j,Key i j→ActualStationaryGraphDegreeKey N k inc i j)
variable (U:Paper.GaugeField N)(cut:Paper.Lattice N)(B:ActualStationaryGraphTensor N k)
variable (r:ActualStationaryLink N→List Read)(stride:ℕ)(a:ℝ)
variable (hs:∀i j p,∀q:Fin k,|(actualStationarySelectedHit inc (decode i j p) q).sign|≤1)
variable (D:ℝ≥0∞)
variable (hr:∀i,actualOldStationaryGeomMeasureRow432 inc Key decode B stride a i≤D)
variable (hc:∀j,actualOldStationaryGeomMeasureColumn432 inc Key decode B stride a j≤D)
variable (hp:∀h s u,‖actualStationaryHPin h s u‖≤1)
local notation "T" t h=>actualStationaryPeriodicDegreeBank inc Key decode (actualStationaryHPullField h t U)
  (actualStationaryGraphColorAverage B) (r∘actualStationaryHPositiveRead h t) stride a
local notation "F" t h=>actualStationaryGraphChannelPush h t (T t h)
local notation "C"=>136*(3:ℝ≥0∞)^(k+2)*D
local notation "Z"=>actualStationaryAveragedDegreeBank inc Key decode U cut B r stride a

theorem actualOldStationaryMeasuredChannelRow432(t:Paper.Lattice N)(h:ActualStationaryHChannel)(i:I)(c:Fin 3):
    (F t h).positiveRowMass i c≤C:=by
  have hR:∀i c,(T t h).positiveRowMass i c≤(3:ℝ≥0∞)^(k+2)*D:=
    fun i c=>(actualOldStationaryPeriodicDegreePositiveRow432 inc Key decode
      (actualStationaryHPullField h t U) B (r∘actualStationaryHPositiveRead h t) stride a hs i c).trans
      (mul_le_mul_left' (hr i) _)
  have hC:∀j d,(T t h).positiveColumnMass j d≤(3:ℝ≥0∞)^(k+2)*D:=
    fun j d=>(actualOldStationaryPeriodicDegreePositiveColumn432 inc Key decode
      (actualStationaryHPullField h t U) B (r∘actualStationaryHPositiveRead h t) stride a hs j d).trans
      (mul_le_mul_left' (hc j) _)
  exact (actualOldStationaryChannelRowPrice432 _ _ hR hC hReal h t (hp h) i c).trans_eq (by ring)

theorem actualOldStationaryMeasuredChannelColumn432(t:Paper.Lattice N)(h:ActualStationaryHChannel)(j:I)(d:Fin 3):
    (F t h).positiveColumnMass j d≤C:=by
  have hR:∀i c,(T t h).positiveRowMass i c≤(3:ℝ≥0∞)^(k+2)*D:=
    fun i c=>(actualOldStationaryPeriodicDegreePositiveRow432 inc Key decode
      (actualStationaryHPullField h t U) B (r∘actualStationaryHPositiveRead h t) stride a hs i c).trans
      (mul_le_mul_left' (hr i) _)
  have hC:∀j d,(T t h).positiveColumnMass j d≤(3:ℝ≥0∞)^(k+2)*D:=
    fun j d=>(actualOldStationaryPeriodicDegreePositiveColumn432 inc Key decode
      (actualStationaryHPullField h t U) B (r∘actualStationaryHPositiveRead h t) stride a hs j d).trans
      (mul_le_mul_left' (hc j) _)
  exact (actualOldStationaryChannelColumnPrice432 _ _ hR hC hReal h t (hp h) j d).trans_eq (by ring)

/-- One exact normalized deterministic H/translation label
per actual path, AP phase restores modulus one. -/
theorem actualOldStationaryFullMeasuredPositiveEntryEq432(i j:I)(c d:Fin 3):
    Z.positiveEntryMass i j c d=
      (∑'t:Paper.Lattice N,∑'h:ActualStationaryHChannel,(F t h).positiveEntryMass i j c d)/
        ((Fintype.card (Paper.Lattice N):ℝ≥0∞)*(Fintype.card ActualStationaryHChannel:ℝ≥0∞)):=by
  unfold positiveEntryMass
  rw [show Z.Path i j=(Σt:Paper.Lattice N,Σh:ActualStationaryHChannel,(F t h).Path i j) from rfl,
    ENNReal.tsum_sigma]
  simp_rw [ENNReal.tsum_sigma,div_eq_mul_inv,ENNReal.tsum_mul_right]
  apply tsum_congr
  intro t
  apply tsum_congr
  intro h
  rw [ENNReal.tsum_mul_right]
  apply tsum_congr
  intro p
  simp [pricedEntry,actualStationaryAveragedDegreeBank,actualStationaryRestoreAP,Matrix.smul_apply,
    smul_eq_mul,norm_mul,actualOldHistoryPaperAPNorm432,ENNReal.ofReal_mul,
    actualOldHistorySignedAxisCard432,ENNReal.ofReal_div_of_pos,mul_assoc,mul_comm,mul_left_comm]

theorem actualOldStationaryFullMeasuredPositiveRow432(i:I)(c:Fin 3):
    Z.positiveRowMass i c≤C:=by
  let V:ℝ≥0∞:=(Fintype.card (Paper.Lattice N):ℝ≥0∞)*(Fintype.card ActualStationaryHChannel:ℝ≥0∞)
  unfold positiveRowMass
  simp_rw [actualOldStationaryFullMeasuredPositiveEntryEq432,div_eq_mul_inv,ENNReal.tsum_mul_right]
  calc
    _=(∑'t:Paper.Lattice N,∑'h:ActualStationaryHChannel,(F t h).positiveRowMass i c)*V⁻¹:=by
      -- Finite endpoint/spin colors and finite translated H
      -- labels reorder exactly before any signed sum.
      simp [positiveRowMass,tsum_fintype,Finset.sum_comm,V]
    _≤(∑'t:Paper.Lattice N,∑'h:ActualStationaryHChannel,C)*V⁻¹:=
      mul_le_mul_right' (ENNReal.tsum_le_tsum (fun t=>ENNReal.tsum_le_tsum (fun h=>
        actualOldStationaryMeasuredChannelRow432 hReal inc Key decode U B r stride a hs D hr hc hp t h i c))) _
    _=C:=by
      simp [V,tsum_fintype,actualOldHistorySignedAxisCard432,mul_assoc,mul_comm,mul_left_comm]

theorem actualOldStationaryFullMeasuredPositiveColumn432(j:I)(d:Fin 3):
    Z.positiveColumnMass j d≤C:=by
  let V:ℝ≥0∞:=(Fintype.card (Paper.Lattice N):ℝ≥0∞)*(Fintype.card ActualStationaryHChannel:ℝ≥0∞)
  unfold positiveColumnMass
  simp_rw [actualOldStationaryFullMeasuredPositiveEntryEq432,div_eq_mul_inv,ENNReal.tsum_mul_right]
  calc
    _=(∑'t:Paper.Lattice N,∑'h:ActualStationaryHChannel,(F t h).positiveColumnMass j d)*V⁻¹:=by
      -- Finite endpoint/spin colors and finite translated H
      -- labels reorder exactly before any signed sum.
      simp [positiveColumnMass,tsum_fintype,Finset.sum_comm,V]
    _≤(∑'t:Paper.Lattice N,∑'h:ActualStationaryHChannel,C)*V⁻¹:=
      mul_le_mul_right' (ENNReal.tsum_le_tsum (fun t=>ENNReal.tsum_le_tsum (fun h=>
        actualOldStationaryMeasuredChannelColumn432 hReal inc Key decode U B r stride a hs D hr hc hp t h j d))) _
    _=C:=by
      simp [V,tsum_fintype,actualOldHistorySignedAxisCard432,mul_assoc,mul_comm,mul_left_comm]

end Step17Source.Occupied.Marked
