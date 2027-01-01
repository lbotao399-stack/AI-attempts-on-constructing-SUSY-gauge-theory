import ActualOldHistoryRootContourBorel432

/-! Direct actual current old stationary source and joint
contour time certificate on the same held physical X,Ustar.
The true numerical Fourier strip receipt is that of the
original actual history cell Gram. The previous G is the
actual measured chronological frozen tensor, not an external
matrix. Flat trial baseline uses same actual wave. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open MeasureTheory
noncomputable section
variable {N M:ℕ+}{Read Z:Type}[MeasurableSpace Z]
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X:Z→Paper.GaugeField N)(Ustar:Z→Paper.GaugeField M)
variable (hX:∀e,Measurable(fun z=>X z e))(hU:∀e,Measurable(fun z=>Ustar z e))
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualOldHistoryPhysicalStationary432 N)
variable (wave:ℂ)(lo hi:ℝ)
variable (hGram:∀i j:ActualCellCompression s.L,Measurable(fun p:Fin 4→ℝ=>
  if p∈physicalMomentumBox then actualOldHistoryCellGram432 hs s (fun μ=>(p μ:ℂ)) i j else 0))
variable (z0:Z)
local notation "B" => ActualOldFixedPathBorel432 (Z×ℝ) (SpinCompression N M) (SpinCompression N M) Read
local notation "V" => fun z:Z×ℝ=>X z.1
local notation "C" => fun z:Z×ℝ=>Ustar z.1
local notation "hV" => fun e=>(hX e).comp measurable_fst
local notation "hC" => fun e=>(hU e).comp measurable_fst
local notation "ζ" => fun z:Z×ℝ=>actualCompressionContourPoint lo hi z.2
local notation "G" => actualOldHistoryStationaryIncomingBorel432 Gin s V hV cutF rX a (z0,0)

def actualOldHistoryJointRootRawContourCertificate432:B:=
  actualOldHistoryBorelCanonicalResolvent432 hs s V C hV hC cutF cutC η K a rX rC G
    (fun _=>wave) ζ measurable_const (actualOldHistoryContourPointBorel432 lo hi) hGram (z0,0)

def actualOldHistoryJointRootFlatContourCertificate432:B:=
  actualOldHistoryBorelCanonicalResolvent432 hs s (fun _ _=>1) (fun _ _=>1)
    (fun _=>measurable_const) (fun _=>measurable_const) cutF cutC η K a rX rC
    (G.scale (fun _=>0) measurable_const) (fun _=>wave) ζ measurable_const
    (actualOldHistoryContourPointBorel432 lo hi) hGram (z0,0)

/-- Raw and flat at same trial wave. This is the literal old
root contour difference (not the inner zero-wave flat Gram
reference). The matched path shape is the explicit physical
raw→flat root iso. -/
theorem actualOldHistoryJointRootContourDifferenceBorel432
    (i:SpinCompression N M)
    (p:(actualOldHistoryJointRootRawContourCertificate432 hs s X Ustar hX hU cutF cutC η K a
      rX rC Gin wave lo hi hGram z0).Path i i)
    (shape:(actualOldHistoryJointRootRawContourCertificate432 hs s X Ustar hX hU cutF cutC η K a
      rX rC Gin wave lo hi hGram z0).Path i i≃
      (actualOldHistoryJointRootFlatContourCertificate432 hs s X hX cutF cutC η K a
      rX rC Gin wave lo hi hGram z0).Path i i):
    Measurable(fun z=>actualOldHistoryRootLogBorelCoeff432 lo hi
      (actualOldHistoryJointRootRawContourCertificate432 hs s X Ustar hX hU cutF cutC η K a
        rX rC Gin wave lo hi hGram z0) i p z-
      actualOldHistoryRootLogBorelCoeff432 lo hi
        (actualOldHistoryJointRootFlatContourCertificate432 hs s X hX cutF cutC η K a
          rX rC Gin wave lo hi hGram z0) i (shape p) z):=
  actualOldHistoryRootLogBorelDifference_measurable432 lo hi _ _ i shape p

end
end Step17Source.Occupied.Marked
