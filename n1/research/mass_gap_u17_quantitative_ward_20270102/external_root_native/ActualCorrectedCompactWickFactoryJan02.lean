import ActualCorrectedHistoryEnvelopeBoundJan02
import ActualExplicitSharpNineMajorantsJan02
import ActualCorrectedStaticPriceIsoJan02

/-! Exact universal all-field per-label compact triangle factory
on the original raw/flat compression and sharp end paths.
This is NOT the small protected grouped row/column cap.
Native replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {N M:ℕ+}{Read:Type}

/-- The actual residual sign is flat-transport MINUS raw. Preserve
full raw-minus-flat label pairing; for finite pointwise boundedness
only, it can be bounded by the sum of the two complete prices. -/
def actualCompressionResidualUniversalMajorantJan02
    (F:ActualCompressionRawFlatPaths (Read:=Read) (SpinCompression N M))
    (L:ℕ)(X:Paper.GaugeField N)(rX:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)
    (p:ActualColorLabelMajorantJan02 F.raw)(q:ActualColorLabelMajorantJan02 F.flat)
    (hX:∀i j x,‖Paper.adjoint (actualOccupiedPaperTransport X
      (actualSpinCompressionFineSite L i) (canonicalRoute (F.raw.lift i j x)))‖≤1):
    ActualColorLabelMajorantJan02 (actualCompressionGroupedResidual F L X rX a) where
  price i j x:=p.price i j x+q.price i j (F.shape i j x)
  nonneg i j x:=add_nonneg (p.nonneg i j x) (q.nonneg i j (F.shape i j x))
  bound i j x:=by
    unfold actualCompressionGroupedResidual
    apply (norm_sub_le _ _).trans
    calc
      _≤q.price i j (F.shape i j x)+p.price i j x:=by
        apply add_le_add _ (p.bound i j x)
        exact (norm_mul_le _ _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (hX i j x)).trans
            (q.bound i j (F.shape i j x)))
      _=_:=add_comm _ _

/-- Actual raw Gram*corrector before grouping, using the literal
same physical S/P/B/H, the one wave and contour parameter. -/
def actualCompressionProductUniversalMajorantJan02
    (S:ActualCountableColorPath (SpinSite N) (SpinSite M) Read)
    (P B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (H:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
    (A:ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read)
    (s:ActualColorLabelMajorantJan02 S)(p:ActualColorLabelMajorantJan02 P)
    (b:ActualColorLabelMajorantJan02 B)(h:ActualColorLabelMajorantJan02 H)
    (k:ActualColorLabelMajorantJan02 A)(z ζ:ℂ):
    ActualColorLabelMajorantJan02 (actualCompressionProductBank S P B H z ζ A) :=
  ((actualColorGramMajorantJan02 S H P B s p b h z).add
    (ActualColorLabelMajorantJan02.one.scale (-ζ))).mul k

variable {I J:Type}

/-- If a literal same-label bank is a fixed scalar times the
actual unitary transported block, its one-label compact price
is the actual scalar modulus, independent of the selected field.
All-zero geometric labels use c=0 (no numerical filter). -/
def actualScalarUnitaryTransportMajorantJan02
    (A:ActualCountableColorPath I J Read)
    (c:∀i j,A.Path i j→ℂ)
    (V:∀i j,A.Path i j→ActualColorBlock)
    (h:∀i j p,A.coeff i j p=c i j p • V i j p)
    (hU:∀i j p,‖V i j p‖≤1):
    ActualColorLabelMajorantJan02 A where
  price i j p:=‖c i j p‖
  nonneg _ _ _:=norm_nonneg _
  bound i j p:=by
    rw [h,norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hU i j p)

/-- The genuine z0 price is a finite witness to all-z label
boundedness only with the actual same-label transport.
This does not prove a uniform all-path row or protected degree. -/
theorem actualCompactUniformOneLabelJan02 {Z:Type}
    (A:Z→ActualCountableColorPath I J Read)(z0:Z)
    (u:∀z,ActualOldColorPathLiftIso432 (A z0) (A z))
    (P:∀z,ActualColorLabelMajorantJan02 (A z))
    (h:∀z,ActualColorLabelMajorantJan02.PriceAgree (u z) (P z0) (P z))
    (i:I)(j:J)(p:(A z0).Path i j):
    ∃b:ℝ,∀z,‖(A z).coeff i j ((u z).shape i j p)‖≤b := by
  refine ⟨(P z0).price i j p,?_⟩
  intro z
  exact ((P z).bound i j ((u z).shape i j p)).trans_eq (h z i j p).symm

section ActualCorrected
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X F:Paper.GaugeField N)
-- The actual coarse field is separate, not the raw fine field.
variable (U:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rF:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
local notation "S0"=>actualOldHistoryCurrentS432 s X cutF a rX
local notation "P0"=>actualOldHistorySymCurrentP0432 hs F cutF η K a rF
local notation "H0"=>actualOldHistorySymCurrentH432 hs s U cutC η K a rC
local notation "B0"=>actualOldHistorySymCurrentB432 hs F cutF η K a rF Gin
local notation "A0"=>actualOldHistoryCellCorrectorBank432 (M:=M) hs s 0 X cutF rX a
local notation "Sflat"=>actualOldHistoryCurrentS432 s (fun _=>1) cutF a rX
local notation "Pflat"=>actualOldHistorySymCurrentP0432 hs (fun _=>1) cutF η K a rF
local notation "Hflat"=>actualOldHistorySymCurrentH432 hs s (fun _=>1) cutC η K a rC
local notation "Bflat"=>actualOldHistorySymCurrentB432 hs (fun _=>1) cutF η K a rF (Gin.scale 0)
local notation "Aflat"=>actualOldHistoryCellCorrectorBank432 (M:=M) hs s 0 (fun _=>1) cutF rX a
local notation "E" z=>actualCorrectedSymCompressionResidualExplicitIsoJan02
  hs s X F U cutF cutC η K a rX rF rC Gin z 0
local notation "Z" z=>actualCorrectedSymCompressionResolventExplicitIsoJan02
  hs s X F U cutF cutC η K a rX rF rC Gin z 0

/-- Actual universal raw/flat residual on the full corrected
same-label compression, for the fixed trial wave z and spectral 0.
Leaf prices are supplied by the fixed scalar transport/entry
envelopes, while actual weak residual cap remains separate. -/
def actualCorrectedSymCompactResidualPriceJan02 (z:ℂ)
    (s0:ActualColorLabelMajorantJan02 S0)(p0:ActualColorLabelMajorantJan02 P0)
    (h0:ActualColorLabelMajorantJan02 H0)(g0:ActualColorLabelMajorantJan02 Gin)
    (a0:ActualColorLabelMajorantJan02 A0)
    (sf:ActualColorLabelMajorantJan02 Sflat)(pf:ActualColorLabelMajorantJan02 Pflat)
    (hf:ActualColorLabelMajorantJan02 Hflat)(af:ActualColorLabelMajorantJan02 Aflat)
    (hu:∀i j p,‖Paper.adjoint (actualOccupiedPaperTransport X
      (actualSpinCompressionFineSite s.L i)
       (canonicalRoute ((actualCorrectedSymPairedCompressionExplicitIsoJan02
        hs s X F U cutF cutC η K a rX rF rC Gin z 0).raw.lift i j p)))‖≤1):
    ActualColorLabelMajorantJan02 (E z) :=
  let b0:=ActualColorLabelMajorantJan02.one.add
    (actualColorStationaryCMajorantJan02 Gin P0 g0 p0)
  let bf:=ActualColorLabelMajorantJan02.one.add
    (actualColorStationaryCMajorantJan02 (Gin.scale 0) Pflat (g0.scale 0) pf)
  actualCompressionResidualUniversalMajorantJan02
    (actualCorrectedSymPairedCompressionExplicitIsoJan02 hs s X F U cutF cutC η K a rX rF rC Gin z 0)
    s.L X rX a
    (actualCompressionProductUniversalMajorantJan02 S0 P0 B0 H0 A0 s0 p0 b0 h0 a0 z 0)
    (actualCompressionProductUniversalMajorantJan02 Sflat Pflat Bflat Hflat Aflat sf pf bf hf af 0 0)
    hu

def actualCorrectedSymCompactRawWickPriceJan02 (z:ℂ)
    (s0:ActualColorLabelMajorantJan02 S0)(p0:ActualColorLabelMajorantJan02 P0)
    (h0:ActualColorLabelMajorantJan02 H0)(g0:ActualColorLabelMajorantJan02 Gin)
    (a0:ActualColorLabelMajorantJan02 A0)(e0:ActualColorLabelMajorantJan02 (E z)):
    ActualPhysicalWickMajorantsJan02
      (actualCorrectedSymWickRawExplicitJan02 hs s X F U cutF cutC η K a rX rF rC Gin z) :=
  let b0:=ActualColorLabelMajorantJan02.one.add
    (actualColorStationaryCMajorantJan02 Gin P0 g0 p0)
  let zi:=actualCompressionCountableInverseMajorantJan02 A0 (E z) a0 e0
  let k:=actualColorKTMajorantJan02 S0 H0 P0 B0 s0 p0 b0 h0 (Z z) zi z
  actualBuildPhysicalWickMajorantsJan02 S0 B0 H0 _ P0 s0 b0 p0 h0 k z

end ActualCorrected
end
end Step17Source.Occupied.Marked
