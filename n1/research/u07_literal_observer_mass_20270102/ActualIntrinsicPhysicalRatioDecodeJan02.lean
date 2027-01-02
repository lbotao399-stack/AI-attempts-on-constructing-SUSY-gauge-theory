import ActualIntrinsicTracePhysicalChartJan02
import B7ActualOldOneUsedRatio432

/-! Direct exact original ratio physical labels to the
canonical local Used. Only active endpoints are reindexed.
The complete original full Gram/source and ordered interior
window chain remain the literal original physical source.
No global ratio index or independently fitted inverse. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRatioEndpointEnvelope851
  XuGap.ActualSelectedWindowMean851 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{I R:Type}[Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Col"=>Link N.val×Fin 3
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)
local notation "U"=>A.used
local notation "loc"=>actualOldRatioUsedLoc432 A
local notation "Gram"=>fullSelectedGram A.w A.rows
local notation "Src"=>fullSelectedSource A.w A.rows
variable (L:ℕ)(r:ℝ)
local notation "Win"=>actualOldReversePhysicalAllWindows432 (N:=N) L r
local notation "g"=>(Real.sqrt A.y)⁻¹

/-- Physical endpoint membership follows from the actual
explicit Z roster on the same local chart, not global
completion admission or numerical branch support. -/
theorem actualIntrinsicRatioEndpointUsedJan02(c:Col)
    (Z:Finset I)(hZ:Z⊆A.used)(hc:∃i∈Z,A.w.loc i=c):
    c∈Set.range loc:=by
  obtain ⟨i,hi,hc⟩:=hc
  exact ⟨⟨i,hZ hi⟩,hc⟩

/-- Every actual explicit physical ratio endpoint is present
in this very canonical trace Used. Repeated endpoint stays
repeated, not a set collapse in the original ordered label. -/
def actualIntrinsicRatioInverseJan02(c:Col)(hc:c∈Set.range loc):U:=
  Classical.choose hc

theorem actualIntrinsicRatioInverse_locJan02(c:Col)(hc:c∈Set.range loc):
    loc (actualIntrinsicRatioInverseJan02 A c hc)=c:=Classical.choose_spec hc

def actualIntrinsicRatioLabelJan02(q:RatioLabel Col Col)
    (h:∀c∈ratioEndpoints q,c∈Set.range loc):RatioLabel Col U:=
  match q with
  | .linear c=>.linear (actualIntrinsicRatioInverseJan02 A c (h c (by simp [ratioEndpoints])))
  | .quadratic c d x xs=>
      .quadratic (actualIntrinsicRatioInverseJan02 A c (h c (by simp [ratioEndpoints])))
        (actualIntrinsicRatioInverseJan02 A d (h d (by simp [ratioEndpoints]))) x xs

def actualIntrinsicRatioPhysicalJan02(q:RatioLabel Col U):RatioLabel Col Col:=
  match q with
  | .linear i=>.linear (loc i)
  | .quadratic i j x xs=>.quadratic (loc i) (loc j) x xs

theorem actualIntrinsicRatioDecodeRoundtripJan02(q:RatioLabel Col Col)
    (h:∀c∈ratioEndpoints q,c∈Set.range loc):
    actualIntrinsicRatioPhysicalJan02 A (actualIntrinsicRatioLabelJan02 A q h)=q:=by
  cases q <;> simp [actualIntrinsicRatioLabelJan02,actualIntrinsicRatioPhysicalJan02,
    actualIntrinsicRatioInverse_locJan02]

local instance : DecidableEq (RatioLabel Col Col):=Classical.decEq _
variable (roster:Finset (RatioLabel Col Col))
variable (hEnd:∀p:roster,∀c∈ratioEndpoints p.val,c∈Set.range loc)
def actualIntrinsicRatioSelectedLabelsJan02:roster↪RatioLabel Col U where
  toFun p:=actualIntrinsicRatioLabelJan02 A p.val (hEnd p)
  inj' p q h:=Subtype.ext (by
    have hh:=congrArg (actualIntrinsicRatioPhysicalJan02 A) h
    simpa [actualIntrinsicRatioDecodeRoundtripJan02] using hh)

def actualIntrinsicRatioMayerJan02(β:ℂ)(p:roster)(z:U→ℝ):ℂ:=
  selectedRatioMayer Gram Win Src β g loc (actualIntrinsicRatioSelectedLabelsJan02 A roster hEnd) p z

def actualIntrinsicRatioF0Jan02(β:ℂ)(p:roster)(z:U→ℝ):ℝ:=
  selectedRatioF0 Gram Win Src β g loc (actualIntrinsicRatioSelectedLabelsJan02 A roster hEnd) p z

def actualIntrinsicRatioXJan02(β:ℂ)(p:roster):ℝ:=
  ratioPrice Gram Win Src β g loc (actualIntrinsicRatioSelectedLabelsJan02 A roster hEnd p)

def actualIntrinsicRatioDJan02(p:roster)(i:U):ℝ:=
  endpointMult (ratioEndpoints (actualIntrinsicRatioSelectedLabelsJan02 A roster hEnd p)) i

end
end Step17Source.Occupied.Marked
