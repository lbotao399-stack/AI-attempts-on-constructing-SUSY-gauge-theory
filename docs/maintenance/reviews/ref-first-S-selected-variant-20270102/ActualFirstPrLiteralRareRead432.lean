import ActualFirstUsedRareOptionalVariant432
import ActualFirstPhysicalPrExactOptional432
import Step05ActualFirstPrNoiseRareProtectedReadRoster432

/-! Literal actual Pr ordered raw read lists and exact Used
subtype. Filter rare representatives only by actual physical
regular link classification. Missing Used receipt cannot be
silently classified as frozen. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851
open scoped Classical BigOperators
variable (N M:ℕ+)
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {F B C K:Type*}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]
variable (X:Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable (regular:Finset (Link (N*2).val))
local notation "Pr" => ActualFirstOriginalPhysicalPr432 N F B regular
variable (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
variable (orderedQ:NativeSite (N*2).val→List F)
variable (midNoise:B→List (Link N.val))(fineNoiseProof:B→List F)
variable (extra:Pr→List (Link (N*2).val))

/-- Original actual logical path order. Noise includes
both hard children of every complete MID read, every actual
proof-fill face and all genuine extra numerical reads. Q
includes every original incident face even when suppressed.
Pr Haar retains its same physical chart link, but not
automatically rare. -/
def actualFirstPrLiteralRawOrder432:Pr→List (Link (N*2).val)
  | p@(.inl f)=>actualFirstPrFineStoredReadList432 N M X f++extra p
  | p@(.inr (.inl b))=>actualFirstPrNoiseFineReadList432 N cutF cutN (midNoise b)
      (actualFirstPrNoiseExtraFineReadList432 N M X (fineNoiseProof b) (extra p))
  | p@(.inr (.inr (.inl x)))=>actualFirstPrQStoredReadList432 N M X orderedQ x++extra p
  | p@(.inr (.inr (.inr (.inl e))))=>e.val::extra p
  | p@(.inr (.inr (.inr (.inr e))))=>e.val::extra p

variable {I R:Type}[Fintype I][DecidableEq I][Fintype R]
variable (A:ActualFirstHeldPhysicalCoordinates N I R)

/-- The exact actual same Used receipt is needed for every
physically regular link in complete logical read order.
Others retain structural read/guard but no Gaussian event.
Repeated physical links remain separate positions. -/
def actualFirstPrLiteralRareUsedOrder432(p:Pr)
    (hUsed:∀e∈actualFirstPrLiteralRawOrder432 N M X regular cutF cutN orderedQ midNoise fineNoiseProof extra p,
      e∈regular→∀c:Fin 3,∃i:A.used,A.w.loc i.val=(e,c)):
    List (ActualFirstRareUsedLink432 A):=
  (actualFirstPrLiteralRawOrder432 N M X regular cutF cutN orderedQ midNoise fineNoiseProof extra p).attach.filterMap
    (fun e=>if h:e.val∈regular then some ⟨e.val,hUsed e.val e.property h⟩ else none)

end Step17Source.Occupied.Marked
