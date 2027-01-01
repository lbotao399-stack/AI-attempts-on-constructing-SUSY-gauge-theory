import Step05ActualFirstOptionalExponentMayerDelta432
import ActualFirstCanonicalEllBaseTailRole432
import ActualStationaryGraphHav432

/-! Actual original long full-minus-cut ell optional scalar role.
Physical signed-coordinate pullback is evaluated on SAME raw fine U
and final output W, using original reference lifted paths. Thus a
signed path is transported exactly rather than recanonicalized after
reflection. Every long tail remains optional even on H200. Actual
selected eligibility/hard protector and full read roster still
belong to the original variant. Genuine protected chart only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
variable (N M:ℕ+)
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

abbrev ActualFirstEllOptionalScalarKey432:Type:=
  ActualStationaryHChannel ×
    (ActualCanonicalEllPair432 (N*2).val⊕ActualCanonicalEllPair432 M.val)

variable {Z:Type}
variable (hrow:ActualHardRowConstants)(srow:ActualFirstSoftConstants)
variable (step:ActualOrdinaryHistoryStep)(R:ℕ)
variable (U:Z→Paper.GaugeField (N*2))(W:Z→Paper.GaugeField M)
variable (cutFine:Paper.Lattice (N*2))(cutOut:Paper.Lattice M)
variable (shiftFine:ActualStationaryHChannel→Paper.Lattice (N*2))
variable (shiftOut:ActualStationaryHChannel→Paper.Lattice M)
variable (maskFine:ActualStationaryHChannel→RegisteredFace (N*2).val→Bool)
variable (maskOut:ActualStationaryHChannel→RegisteredFace M.val→Bool)
variable (weight:ActualStationaryHChannel→ℝ)(βunit:ℂ)

def actualFirstSignedEllOptionalExponent432 (z:Z)
    (key:ActualFirstEllOptionalScalarKey432 N M):ℂ:=
  βunit*(weight key.1:ℂ)*
    (match key.2 with
    | .inl p=>(actualFirstFineEllTail432 hrow
        (sourceConfig (N*2) cutFine
          (actualStationaryHPullField key.1 (shiftFine key.1) (U z)))
        R (maskFine key.1) p:ℂ)
    | .inr p=>(actualFirstOutEllTail432 hrow srow step
        (sourceConfig M cutOut
          (actualStationaryHPullField key.1 (shiftOut key.1) (W z)))
        R (maskOut key.1) p:ℂ))

def actualFirstSignedEllOptionalScalar432
    (eligible:ActualFirstEllOptionalScalarKey432 N M→Bool)
    (z:Z)(key:ActualFirstEllOptionalScalarKey432 N M):ℂ:=
  if eligible key then actualFirstOptionalExponentMayer432
    (actualFirstSignedEllOptionalExponent432 N M hrow srow step R U W cutFine cutOut
      shiftFine shiftOut maskFine maskOut weight βunit z key) else 0

theorem actualFirstSignedEllOptionalScalarDelta432
    (eligible:ActualFirstEllOptionalScalarKey432 N M→Bool)
    (z w:Z)(key:ActualFirstEllOptionalScalarKey432 N M)(h:eligible key=true)
    (d p:ℝ)
    (hd:‖actualFirstSignedEllOptionalExponent432 N M hrow srow step R U W cutFine cutOut
      shiftFine shiftOut maskFine maskOut weight βunit z key-
      actualFirstSignedEllOptionalExponent432 N M hrow srow step R U W cutFine cutOut
      shiftFine shiftOut maskFine maskOut weight βunit w key‖≤d)
    (hp:‖actualFirstSignedEllOptionalExponent432 N M hrow srow step R U W cutFine cutOut
      shiftFine shiftOut maskFine maskOut weight βunit w key‖≤p):
    ‖actualFirstSignedEllOptionalScalar432 N M hrow srow step R U W cutFine cutOut
      shiftFine shiftOut maskFine maskOut weight βunit eligible z key-
      actualFirstSignedEllOptionalScalar432 N M hrow srow step R U W cutFine cutOut
      shiftFine shiftOut maskFine maskOut weight βunit eligible w key‖≤d*Real.exp (p+d):=by
  simp only [actualFirstSignedEllOptionalScalar432,h,if_true]
  exact actualFirstOptionalExponentMayerDeltaCommonBound432 _ _ d p hd hp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstSignedEllOptionalScalarDelta432
