import ActualOldStationarySpinPositiveMass432
import ActualOldHistorySymmetricPhysicalBand432

/-! True positive complete price of the authorized POST-full
sign symmetry average. Every actual h and two endpoint spin
labels retained; no earlier nonlinear average. Native actual
Pin/realForm unitary-entry receipts named (source unavailable).
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualCountableColorPath
open scoped BigOperators ENNReal Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}
local notation "I"=>SpinSite N
variable (A:ActualCountableColorPath I I Read)(b:ℝ≥0∞)
variable (hRow:∀i c,A.positiveRowMass i c≤b)(hCol:∀j d,A.positiveColumnMass j d≤b)

theorem actualOldSpinRealityAverageCompleteRow432
    (hReal:∀a d,‖Paper.realForm a d‖≤1)(i:I)(c:Fin 3):
    (actualStationarySpinRealityAverage A).positiveRowMass i c≤
      ENNReal.ofReal (1/2:ℝ)*(b+16*b):=by
  have hI:=actualOldSpinPushCompleteRowPrice432 A (Equiv.refl (Paper.Lattice N))
    (actualStationarySpinRealityImage A) (actualOldSpinRealityPositiveEntry432 A hReal) b hRow i c
  unfold actualStationarySpinRealityAverage
  rw [positiveRowMass_scale,positiveRowMass_add]
  simp only [Complex.norm_div,Complex.norm_one,Complex.norm_ofNat]
  exact mul_le_mul_left' (add_le_add (hRow i c) hI) _

theorem actualOldSpinRealityAverageCompleteColumn432
    (hReal:∀a d,‖Paper.realForm a d‖≤1)(j:I)(d:Fin 3):
    (actualStationarySpinRealityAverage A).positiveColumnMass j d≤
      ENNReal.ofReal (1/2:ℝ)*(b+16*b):=by
  have hI:=actualOldSpinPushCompleteColumnPrice432 A (Equiv.refl (Paper.Lattice N))
    (actualStationarySpinRealityImage A) (actualOldSpinRealityPositiveEntry432 A hReal) b hCol j d
  unfold actualStationarySpinRealityAverage
  rw [positiveColumnMass_scale,positiveColumnMass_add]
  simp only [Complex.norm_div,Complex.norm_one,Complex.norm_ofNat]
  exact mul_le_mul_left' (add_le_add (hCol j d) hI) _

variable (hs:List ActualSmoothOccupiedStep)(U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
local notation "T" h=>actualOldHistoryUnsymSignBank432 hs (actualStationaryHPullField h 0 U)
  (actualOldSignedPhysicalPulledCut432 h 0 cut) η K (r∘actualStationaryHPositiveRead h 0) stride a
local notation "P" h=>actualOldHistorySignedFullSignSummand432 hs U cut η K r stride a h
variable (B:ℝ≥0∞)
variable (hTrow:∀h i c,(T h).positiveRowMass i c≤B)
variable (hTcol:∀h j d,(T h).positiveColumnMass j d≤B)
variable (hPin:∀h α β,‖actualStationaryHPin h α β‖≤1)
variable (hReal:∀α β,‖Paper.realForm α β‖≤1)

theorem actualOldSignedAxisParityNorm432(h:ActualStationaryHChannel):
    ‖actualOldHistorySignedAxisParity432 h‖=1:=by
  unfold actualOldHistorySignedAxisParity432
  split <;> simp

theorem actualOldHistorySignedFullSignRowPrice432(h:ActualStationaryHChannel)(i:I)(c:Fin 3):
    (P h).positiveRowMass i c≤16*B:=by
  have hP:=actualOldSpinPushCompleteRowPrice432 (T h)
    (actualOldStationarySpatialEquiv432 h 0) (actualStationarySpinSpatialPush h 0 (T h))
    (actualOldSpinSpatialPositiveEntry432 (T h) h 0 (hPin h)) B (hTrow h) i c
  unfold actualOldHistorySignedFullSignSummand432
  rw [positiveRowMass_scale,actualOldSignedAxisParityNorm432]
  simpa using hP

theorem actualOldHistorySignedFullSignColumnPrice432(h:ActualStationaryHChannel)(j:I)(d:Fin 3):
    (P h).positiveColumnMass j d≤16*B:=by
  have hP:=actualOldSpinPushCompleteColumnPrice432 (T h)
    (actualOldStationarySpatialEquiv432 h 0) (actualStationarySpinSpatialPush h 0 (T h))
    (actualOldSpinSpatialPositiveEntry432 (T h) h 0 (hPin h)) B (hTcol h) j d
  unfold actualOldHistorySignedFullSignSummand432
  rw [positiveColumnMass_scale,actualOldSignedAxisParityNorm432]
  simpa using hP

local notation "F"=>actualOldHistoryAxisFullSignAverage432 hs U cut η K r stride a
theorem actualOldHistoryAxisAveragePositiveEntryEq432(i j:I)(c d:Fin 3):
    F.positiveEntryMass i j c d=(∑'h:ActualStationaryHChannel,(P h).positiveEntryMass i j c d)/
      (Fintype.card ActualStationaryHChannel:ℝ≥0∞):=by
  unfold positiveEntryMass
  rw [show F.Path i j=(Σh:ActualStationaryHChannel,(P h).Path i j) from rfl,ENNReal.tsum_sigma]
  rw [div_eq_mul_inv,mul_comm,ENNReal.tsum_mul_left]
  apply tsum_congr
  intro h
  rw [ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  simp [pricedEntry,actualOldHistoryAxisFullSignAverage432,Matrix.smul_apply,smul_eq_mul,norm_mul,
    mul_assoc,ENNReal.ofReal_mul (norm_nonneg _),actualOldHistorySignedAxisCard432,
    ENNReal.ofReal_div_of_pos]

theorem actualOldHistoryAxisAverageRowPrice432(i:I)(c:Fin 3):
    F.positiveRowMass i c≤16*B:=by
  have hh:∀h:ActualStationaryHChannel,
      (P h).positiveRowMass i c≤16*B:=
    fun h=>actualOldHistorySignedFullSignRowPrice432 hs U cut η K r stride a B hTrow hPin h i c
  unfold positiveRowMass
  simp_rw [actualOldHistoryAxisAveragePositiveEntryEq432,div_eq_mul_inv,ENNReal.tsum_mul_right]
  calc
    _=(∑'j:I,∑'h:ActualStationaryHChannel,∑'d:Fin 3,(P h).positiveEntryMass i j c d)*
      (Fintype.card ActualStationaryHChannel:ℝ≥0∞)⁻¹:=by
      congr 1
      apply tsum_congr
      intro j
      rw [ENNReal.tsum_comm]
    _=(∑'h:ActualStationaryHChannel,(P h).positiveRowMass i c)*
      (Fintype.card ActualStationaryHChannel:ℝ≥0∞)⁻¹:=by
      rw [ENNReal.tsum_comm]
      rfl
    _≤(∑'h:ActualStationaryHChannel,16*B)*(Fintype.card ActualStationaryHChannel:ℝ≥0∞)⁻¹:=
      mul_le_mul_right' (ENNReal.tsum_le_tsum hh) _
    _=_:=by simp [tsum_fintype,actualOldHistorySignedAxisCard432,mul_comm,mul_left_comm,mul_assoc]

theorem actualOldHistoryAxisAverageColumnPrice432(j:I)(d:Fin 3):
    F.positiveColumnMass j d≤16*B:=by
  have hh:∀h:ActualStationaryHChannel,
      (P h).positiveColumnMass j d≤16*B:=
    fun h=>actualOldHistorySignedFullSignColumnPrice432 hs U cut η K r stride a B hTcol hPin h j d
  unfold positiveColumnMass
  simp_rw [actualOldHistoryAxisAveragePositiveEntryEq432,div_eq_mul_inv,ENNReal.tsum_mul_right]
  calc
    _=(∑'i:I,∑'h:ActualStationaryHChannel,∑'c:Fin 3,(P h).positiveEntryMass i j c d)*
      (Fintype.card ActualStationaryHChannel:ℝ≥0∞)⁻¹:=by
      congr 1
      apply tsum_congr
      intro i
      rw [ENNReal.tsum_comm]
    _=(∑'h:ActualStationaryHChannel,(P h).positiveColumnMass j d)*
      (Fintype.card ActualStationaryHChannel:ℝ≥0∞)⁻¹:=by
      rw [ENNReal.tsum_comm]
      rfl
    _≤(∑'h:ActualStationaryHChannel,16*B)*(Fintype.card ActualStationaryHChannel:ℝ≥0∞)⁻¹:=
      mul_le_mul_right' (ENNReal.tsum_le_tsum hh) _
    _=_:=by simp [tsum_fintype,actualOldHistorySignedAxisCard432,mul_comm,mul_left_comm,mul_assoc]

local notation "H"=>actualOldHistoryHermitianFullSign432 hs U cut η K r stride a
theorem actualOldHistoryHermitianFullSignRowPrice432(i:I)(c:Fin 3):
    H.positiveRowMass i c≤16*B:=by
  unfold actualOldHistoryHermitianFullSign432
  rw [positiveRowMass_scale,positiveRowMass_add,actualOldPathAdjPositiveRowEq432]
  have hr:=actualOldHistoryAxisAverageRowPrice432 hs U cut η K r stride a B hTrow hPin i c
  have hc:=actualOldHistoryAxisAverageColumnPrice432 hs U cut η K r stride a B hTcol hPin i c
  exact (mul_le_mul_left' (add_le_add hr hc) _).trans_eq (by norm_num;ring)
theorem actualOldHistoryHermitianFullSignColumnPrice432(j:I)(d:Fin 3):
    H.positiveColumnMass j d≤16*B:=by
  unfold actualOldHistoryHermitianFullSign432
  rw [positiveColumnMass_scale,positiveColumnMass_add,actualOldPathAdjPositiveColumnEq432]
  have hr:=actualOldHistoryAxisAverageRowPrice432 hs U cut η K r stride a B hTrow hPin j d
  have hc:=actualOldHistoryAxisAverageColumnPrice432 hs U cut η K r stride a B hTcol hPin j d
  exact (mul_le_mul_left' (add_le_add hc hr) _).trans_eq (by norm_num;ring)

theorem actualOldHistorySymmetricFullSignRowPrice432(i:I)(c:Fin 3):
    (actualOldHistorySymmetricFullSign432 hs U cut η K r stride a).positiveRowMass i c≤136*B:=by
  have h:=actualOldSpinRealityAverageCompleteRow432 H (16*B)
    (actualOldHistoryHermitianFullSignRowPrice432 hs U cut η K r stride a B hTrow hTcol hPin)
    hReal i c
  exact h.trans_eq (by norm_num;ring)
theorem actualOldHistorySymmetricFullSignColumnPrice432(j:I)(d:Fin 3):
    (actualOldHistorySymmetricFullSign432 hs U cut η K r stride a).positiveColumnMass j d≤136*B:=by
  have h:=actualOldSpinRealityAverageCompleteColumn432 H (16*B)
    (actualOldHistoryHermitianFullSignColumnPrice432 hs U cut η K r stride a B hTrow hTcol hPin)
    hReal j d
  exact h.trans_eq (by norm_num;ring)

theorem actualOldHistorySymmetricProjectionRowPrice432(i:I)(c:Fin 3):
    (actualOldHistorySymmetricProjectionBank432 hs U cut η K r stride a).positiveRowMass i c≤
      ENNReal.ofReal (1/2:ℝ)*(1+136*B):=by
  unfold actualOldHistorySymmetricProjectionBank432
  rw [positiveRowMass_scale,positiveRowMass_add,positiveRowMass_one]
  norm_num only [Complex.norm_div,Complex.norm_one,Complex.norm_ofNat]
  exact mul_le_mul_left' (add_le_add_left
    (actualOldHistorySymmetricFullSignRowPrice432 hs U cut η K r stride a B hTrow hTcol hPin hReal i c) 1) _
theorem actualOldHistorySymmetricProjectionColumnPrice432(j:I)(d:Fin 3):
    (actualOldHistorySymmetricProjectionBank432 hs U cut η K r stride a).positiveColumnMass j d≤
      ENNReal.ofReal (1/2:ℝ)*(1+136*B):=by
  unfold actualOldHistorySymmetricProjectionBank432
  rw [positiveColumnMass_scale,positiveColumnMass_add,positiveColumnMass_one]
  norm_num only [Complex.norm_div,Complex.norm_one,Complex.norm_ofNat]
  exact mul_le_mul_left' (add_le_add_left
    (actualOldHistorySymmetricFullSignColumnPrice432 hs U cut η K r stride a B hTrow hTcol hPin hReal j d) 1) _

end Step17Source.Occupied.Marked
