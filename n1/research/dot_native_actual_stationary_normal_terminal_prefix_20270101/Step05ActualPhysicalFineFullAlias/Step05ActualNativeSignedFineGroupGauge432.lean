import Step05ActualNativeFineGroupGaugeExact432
import Step05ActualNativeSignedGradient432

/-! Actual signed full original fine scalar gauge invariance.
A physical signed channel pulls positive edges or the true inverse
at the negative predecessor, transporting its site gauge exactly.
Same old E cover and compact Wilson half-chord retained. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
variable (N:ℕ+)
local instance signedFineGaugeN : NeZero N.val:=⟨N.ne_zero⟩

def rawTopActualColorSquareValue432(F:Fin 3→ℝ→ℝ)(t:ℝ):ℝ:=∑a:Fin 3,F a t*F a t

def rawTopOriginalActualChordValue432(A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(q:HistTwo)(w:ℝ):ℝ:=
  chord (rawTopPositiveSquareGroup432 (rawTopPhysicalRealFrame432 A w) x
    (orderedFaceAxis q 0) (orderedFaceAxis q 1))^2

def rawTopOriginalPhysicalFineFaceScalar432(steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(A:RawTopPhysicalPotential432 N.val)(x:Site N.val)(p:HistTwo)(w:ℝ):ℝ:=
  row.cdfine*(rawTopOriginalActualChordValue432 N A x p w/2)+
    rawTopActualColorSquareValue432 (fun a=>rawTopOriginalActualEllValue432 N steps row A (x,p,a)) w/2

def rawTopOriginalPhysicalFineScalar432(steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(A:RawTopPhysicalPotential432 N.val)(w:ℝ):ℝ:=
  ∑x:Site N.val,∑p:HistTwo,rawTopOriginalPhysicalFineFaceScalar432 N steps row A x p w

def rawTopOriginalPhysicalSignedFineScalar432(steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(cut center:RawTopOrdinaryCoordinate432 N)
    (A:RawTopPhysicalPotential432 N.val)(w:ℝ):ℝ:=
  (∑h:RawTopOrdinarySignedChannel432,rawTopOriginalPhysicalFineScalar432 N steps row
    (rawTopOrdinarySignedPotential432 N cut center h A) w)/
    (Fintype.card RawTopOrdinarySignedChannel432:ℝ)

def rawTopNativeSignedConfig432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(U:Config N.val):Config N.val:=
  fun e=>let x:=rawTopOrdinarySignedNativeSite432 N cut center h e.1
    let j:=h.1 e.2
    if h.2 e.2 then U (x,j) else (U (retreat x j,j))⁻¹

theorem rawTopNativeSignedConfigGauge432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(U:Config N.val)(g:Site N.val→SU2):
    rawTopNativeSignedConfig432 N cut center h (actualOldLocalGaugeField432 g U)=
      actualOldLocalGaugeField432 (fun x=>g (rawTopOrdinarySignedNativeSite432 N cut center h x))
        (rawTopNativeSignedConfig432 N cut center h U):=by
  funext e
  unfold rawTopNativeSignedConfig432 actualOldLocalGaugeField432
  dsimp only
  rw [rawTopNativeSignedSiteAdvance432]
  by_cases he:h.2 e.2
  · simp [he]
  · simp [he,advance_retreat]
    group

theorem rawTopNativeSignedConfigRealRead432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(A:RawTopPhysicalPotential432 N.val)(w:ℝ):
    rawTopNativeSignedConfig432 N cut center h (rawTopPhysicalRealFrame432 A w)=
    rawTopPhysicalRealFrame432 (rawTopOrdinarySignedPotential432 N cut center h A) w:=by
  funext e
  unfold rawTopNativeSignedConfig432 rawTopPhysicalRealFrame432 rawTopOrdinarySignedPotential432
  by_cases he:h.2 e.2
  · simp [he]
  · simp [he]
    rw [←actualOldFrameExpGroupNegInv432]
    try congr 1
    try funext c
    try ring

theorem rawTopNativeGaugeConjChord432(g U:SU2):chord (g*U*g⁻¹)=chord U:=by
  unfold chord
  rw [fund_mul,fund_mul,fund_inv]
  congr 2
  unfold traceReal
  rw [Matrix.trace_mul_comm,←mul_assoc,fund_unitaryL,one_mul]

def rawTopNativePhysicalFineGroupScalar432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (U:Config N.val):ℝ:=
  ∑x:Site N.val,∑p:HistTwo, (
    row.cdfine*(chord (rawTopPositiveSquareGroup432 U x (orderedFaceAxis p 0) (orderedFaceAxis p 1))^2/2)+
    (∑a:Fin 3,(rawTopNativeGroupEllValue432 N steps row U x p a)^2)/2)

theorem rawTopNativePhysicalFineGroupGauge432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hAbs:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (U:Config N.val)(g:Site N.val→SU2):
    rawTopNativePhysicalFineGroupScalar432 N steps row (actualOldLocalGaugeField432 g U)=rawTopNativePhysicalFineGroupScalar432 N steps row U:=by
  unfold rawTopNativePhysicalFineGroupScalar432
  simp_rw [rawTopNativePositiveFaceGauge432,rawTopNativeGaugeConjChord432]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro p _
  have he:=rawTopNativeGroupEllGauge432 N steps row hAbs U g x p
  have hn:=congrArg (fun F:Fin 3→ℝ=>∑a:Fin 3,(F a)^2) he
  change (∑a:Fin 3,(rawTopNativeGroupEllValue432 N steps row (actualOldLocalGaugeField432 g U) x p a)^2)=_ at hn
  rw [rawTopNativeOrthogonalSquared432] at hn
  rw [hn]

def rawTopNativeSignedFineGroupScalar432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cut center:RawTopOrdinaryCoordinate432 N)(U:Config N.val):ℝ:=
  (∑h:RawTopOrdinarySignedChannel432,rawTopNativePhysicalFineGroupScalar432 N steps row
    (rawTopNativeSignedConfig432 N cut center h U))/(Fintype.card RawTopOrdinarySignedChannel432:ℝ)

theorem rawTopNativeSignedFineGroupGauge432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hAbs:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (cut center:RawTopOrdinaryCoordinate432 N)(U:Config N.val)(g:Site N.val→SU2):
    rawTopNativeSignedFineGroupScalar432 N steps row cut center (actualOldLocalGaugeField432 g U)=
    rawTopNativeSignedFineGroupScalar432 N steps row cut center U:=by
  unfold rawTopNativeSignedFineGroupScalar432
  simp_rw [rawTopNativeSignedConfigGauge432,rawTopNativePhysicalFineGroupGauge432 N steps row hAbs]

theorem rawTopNativeSignedFineGroupRealRead432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cut center:RawTopOrdinaryCoordinate432 N)(A:RawTopPhysicalPotential432 N.val)(w:ℝ):
    rawTopNativeSignedFineGroupScalar432 N steps row cut center (rawTopPhysicalRealFrame432 A w)=
    rawTopOriginalPhysicalSignedFineScalar432 N steps row cut center A w:=by
  unfold rawTopNativeSignedFineGroupScalar432 rawTopOriginalPhysicalSignedFineScalar432
  simp_rw [rawTopNativeSignedConfigRealRead432]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  unfold rawTopNativePhysicalFineGroupScalar432 rawTopOriginalPhysicalFineScalar432 rawTopOriginalPhysicalFineFaceScalar432
    rawTopOriginalActualChordValue432 rawTopActualColorSquareValue432
  simp_rw [←rawTopNativeGroupEllRealRead432,pow_two]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedFineGroupGauge432
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedFineGroupRealRead432
