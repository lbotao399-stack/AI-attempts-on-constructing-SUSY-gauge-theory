import ActualOldOrdinarySclFullRow432
import B7ActualOldWilsonMeasuredC3Chronology432
import ActualOldAllChannelCopiedAffineRows432

/-! Literal actual old one-grid represented-Wilson top startup:
same empty original gauge history, true selected raw direct
and full ell row, actual initial C3/C4 numerical records.
The three branches of primary (16.4) before local curvature
conversion. This is not an independent Scl polynomial or
hard-two row. Complete lifted (16.2) Bianchi correction
roster and its analytic norm remain source receipts. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

/-- Actual original Wilson/base difference at one physical
positive top face in the actual signed channel raw field.
No coupling multiplier yet. Full square uses [] OLD
history (top H=I), never a hard2 prefix. -/
def actualOldTopWilsonResidualRow432
    (row:ActualOrdinaryRowConstants)(bf t rsel:ℝ)
    (U:Paper.GaugeField N)(p:ActualOrdinarySclFace432 N):ℝ:=
  (actualOrdinarySclFaceChord432 U p)^2/2 -
    actualOrdinarySclDirect432 row bf t U p -
    actualOldOrdinarySclFullSquare432 [] row U t rsel p

theorem actualOldTopSelfSelector432
    (U:Paper.GaugeField N)(t rsel:ℝ)(p:ActualOrdinarySclFace432 N)
    (h:actualOrdinarySclSelector432 U t rsel p=true):
    actualOrdinarySclFaceChord432 U p≤t:=by
  have h' : ∀ q:ActualOrdinarySclFace432 N,
      actualOrdinarySclFaceChord432 U q≤
        t*Real.exp ((actualOrdinarySclFaceDistance432 p q:ℝ)/rsel):=by
    simpa [actualOrdinarySclSelector432] using h
  simpa [actualOrdinarySclFaceDistance432,nativeSupSelf] using h' p

/-- Actual failed face: the literal self query forces
selector false, not an additional selected seed. -/
theorem actualOldTopWilsonBadRow432
    (row:ActualOrdinaryRowConstants)(bf t rsel:ℝ)
    (U:Paper.GaugeField N)(p:ActualOrdinarySclFace432 N)
    (hp:t<actualOrdinarySclFaceChord432 U p):
    actualOldTopWilsonResidualRow432 row bf t rsel U p=
      (actualOrdinarySclFaceChord432 U p)^2/2-
      bf*t*actualOrdinarySclFaceChord432 U p:=by
  have hm:actualOrdinarySclSelector432 U t rsel p=false:=by
    cases h:actualOrdinarySclSelector432 U t rsel p
    · rfl
    · exact False.elim (not_le_of_gt hp (actualOldTopSelfSelector432 U t rsel p h))
  simp [actualOldTopWilsonResidualRow432,actualOrdinarySclDirect432,
    actualOldOrdinarySclFullSquare432,not_le_of_gt hp,hm]

theorem actualOldTopWilsonBadRowReserve432
    (row:ActualOrdinaryRowConstants)(bf t rsel:ℝ)
    (U:Paper.GaugeField N)(p:ActualOrdinarySclFace432 N)
    (hp:t<actualOrdinarySclFaceChord432 U p)
    (ht:0≤t)(hb:0≤bf)(hbf:bf≤1/8):
    3*(actualOrdinarySclFaceChord432 U p)^2/8≤
      actualOldTopWilsonResidualRow432 row bf t rsel U p:=by
  rw [actualOldTopWilsonBadRow432 row bf t rsel U p hp]
  have hr:0≤actualOrdinarySclFaceChord432 U p:=ht.trans hp.le
  have hmul:bf*t*actualOrdinarySclFaceChord432 U p≤
      (1/8:ℝ)*actualOrdinarySclFaceChord432 U p*
        actualOrdinarySclFaceChord432 U p:=
    mul_le_mul_of_nonneg_right (mul_le_mul hbf hp.le ht (by norm_num)) hr
  nlinarith only [hmul]

/-- True good direct face with actual relaxed selector
failure: no transported square retained, positive leftover
price. Its failed candidate read (not numerical p alone)
is registered by existing actual selector roster. -/
theorem actualOldTopWilsonDroppedGoodRow432
    (row:ActualOrdinaryRowConstants)(bf t rsel:ℝ)
    (U:Paper.GaugeField N)(p:ActualOrdinarySclFace432 N)
    (hg:actualOrdinarySclFaceChord432 U p≤t)
    (hm:actualOrdinarySclSelector432 U t rsel p=false):
    actualOldTopWilsonResidualRow432 row bf t rsel U p=
      (1-row.cdfine)*(actualOrdinarySclFaceChord432 U p)^2/2:=by
  simp [actualOldTopWilsonResidualRow432,actualOrdinarySclDirect432,
    actualOldOrdinarySclFullSquare432,hg,hm]
  ring

/-- Actual direct based top curvature at p. Zero lift route,
same face label and actual physical sourceLink convention. -/
def actualOldTopKp432 (U:Paper.GaugeField N)(p:ActualOrdinarySclFace432 N)
    (a:Fin 3):ℝ:=
  (actualStationaryBasedValue U p.1
    (actualOrdinarySclColumnBased432 ((fun _=>0),p.2)) a).re

def actualOldTopEllRow432 (row:ActualOrdinaryRowConstants)
    (U:Paper.GaugeField N)(p:ActualOrdinarySclFace432 N)(a:Fin 3):ℝ:=
  ∑' q:ActualOrdinarySclColumn432,actualOldOrdinarySclColumnValue432 [] row U p q a

/-- Numerical full remainder at the true same p before
expanding its original Bianchi/path roster (16.2). The
definition alone is NOT a two-chord absolute-entry price. -/
def actualOldTopEllRemainder432 (row:ActualOrdinaryRowConstants)
    (U:Paper.GaugeField N)(p:ActualOrdinarySclFace432 N)(a:Fin 3):ℝ:=
  actualOldTopEllRow432 row U p a-
    Real.sqrt (1-row.cdfine)*actualOldTopKp432 U p a

def actualOldTopWilsonKeptResidual432 (row:ActualOrdinaryRowConstants)
    (U:Paper.GaugeField N)(p:ActualOrdinarySclFace432 N):ℝ:=
  (1-row.cdfine)/2*((actualOrdinarySclFaceChord432 U p)^2-
    ∑ a:Fin 3,(actualOldTopKp432 U p a)^2) -
    Real.sqrt (1-row.cdfine)*
      ∑ a:Fin 3,actualOldTopKp432 U p a*actualOldTopEllRemainder432 row U p a -
    (∑ a:Fin 3,(actualOldTopEllRemainder432 row U p a)^2)/2

/-- Exact primary kept-row (16.4) on the true selected OLD
numerical row, not a separate Taylor polynomial. -/
theorem actualOldTopWilsonKeptRow432
    (row:ActualOrdinaryRowConstants)(hcd:row.cdfine≤1)(bf t rsel:ℝ)
    (U:Paper.GaugeField N)(p:ActualOrdinarySclFace432 N)
    (hm:actualOrdinarySclSelector432 U t rsel p=true):
    actualOldTopWilsonResidualRow432 row bf t rsel U p=
      actualOldTopWilsonKeptResidual432 row U p:=by
  have hg:=actualOldTopSelfSelector432 U t rsel p hm
  let c:=Real.sqrt (1-row.cdfine)
  let k:=actualOldTopKp432 U p
  let v:=actualOldTopEllRow432 row U p
  let e:=actualOldTopEllRemainder432 row U p
  have hc:c^2=1-row.cdfine:=Real.sq_sqrt (by linarith)
  have he (a:Fin 3):v a=c*k a+e a:=by
    dsimp [v,c,k,e,actualOldTopEllRemainder432]
    ring
  have hsum:(∑ a:Fin 3,(v a)^2)=
      c^2*(∑ a:Fin 3,(k a)^2)+
      2*c*(∑ a:Fin 3,k a*e a)+(∑ a:Fin 3,(e a)^2):=by
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [he a]
    ring
  change (actualOrdinarySclFaceChord432 U p)^2/2-
      actualOrdinarySclDirect432 row bf t U p-
      actualOldOrdinarySclFullSquare432 [] row U t rsel p=
    (1-row.cdfine)/2*((actualOrdinarySclFaceChord432 U p)^2-∑ a:Fin 3,(k a)^2)-
      c*(∑ a:Fin 3,k a*e a)-(∑ a:Fin 3,(e a)^2)/2
  have hd:actualOrdinarySclDirect432 row bf t U p=
      row.cdfine*(actualOrdinarySclFaceChord432 U p)^2/2:=by
    simp [actualOrdinarySclDirect432,hg]
  have hv:actualOldOrdinarySclFullSquare432 [] row U t rsel p=
      (∑ a:Fin 3,(v a)^2)/2:=by
    simp [actualOldOrdinarySclFullSquare432,hm,v,actualOldTopEllRow432]
  rw [hd,hv,hsum,hc]
  ring

/-- Actual original nonzero initial C3/C4 record banks on
the single raw N period; use the very same top row/mesh as
the old measured chronology. Values and complete read paths
are those of actual ordinary raw Scl, not hard2 prefix. -/
def actualOldTopC3Records432
    (row:ActualOrdinaryRowConstants)(topMeshes:ActualFlagshipWilsonTopFamily432):
    ActualClassicalC3CoverKey432 N×ActualStationaryHChannel→ActualOrdinaryClassicalC3Record N:=
  actualFlagshipBareRectWilsonPrior3_432 row topMeshes []

def actualOldTopC4Records432
    (row:ActualOrdinaryRowConstants)(topMeshes:ActualFlagshipWilsonTopFamily432):
    ActualClassicalC4CoverKey432 N×ActualStationaryHChannel→ActualOrdinaryClassicalC4Record N:=
  actualFlagshipBareRectWilsonPrior4_432 row topMeshes []

/-- Actual all-channel old top raw field, NOT copied coarse
V. Literal same native stored signed pull (cut+1 pivot), no
hard-two geometry or factor. The physical face/read decoder
of that channel precedes owner and guard assignment. -/
def actualOldTopRawChannelField432
    (cut:Paper.Lattice N)(U:XuGap.ActualFiniteSU2OverlapU01.Config N.val)
    (h:ActualFirstSignedChannel432):Paper.GaugeField N:=
  actualNativeFieldToPaper N cut (actualOldOrdinarySignedNativeField432 N cut U h)

def actualOldTopWilsonResidualChannel432
    (row:ActualOrdinaryRowConstants)(bf t rsel:ℝ)(cut:Paper.Lattice N)
    (U:XuGap.ActualFiniteSU2OverlapU01.Config N.val)
    (h:ActualFirstSignedChannel432)(p:ActualOrdinarySclFace432 N):ℝ:=
  (1/384:ℝ)*actualOldTopWilsonResidualRow432 row bf t rsel
    (actualOldTopRawChannelField432 cut U h) p

/-- One channel weight only (not squared sqrt factors again).
This is a numerical total descriptor; original local label
and owner registration precedes connected summation. -/
def actualOldTopWilsonResidualAveraged432
    (row:ActualOrdinaryRowConstants)(bf t rsel:ℝ)(cut:Paper.Lattice N)
    (U:XuGap.ActualFiniteSU2OverlapU01.Config N.val):ℝ:=
  ∑ h:ActualFirstSignedChannel432,∑ p:ActualOrdinarySclFace432 N,
    actualOldTopWilsonResidualChannel432 row bf t rsel cut U h p

end Step17Source.Occupied.Marked
