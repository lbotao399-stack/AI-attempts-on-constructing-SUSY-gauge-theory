import Step05ActualFirstOriginalPhysicalPrRoster432
import OriginalActualGeneratedOwnerModulus851

/-! Literal broad chart + retained regular Haar query follows from
the actual H304 membership of ANY endpoint of an actual regular
hard U input, for the SAME original seed owner. No chart chosen
by current numerical nonzero or another owner's seed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualGeneratedOwnerModulus851
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {F B C K Seed:Type}[Fintype F][Fintype B][Fintype C][Fintype K][Fintype Seed]
 [DecidableEq F][DecidableEq B][DecidableEq C]
variable (X:Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable (cutFine:Paper.Lattice(N*2))(cutMid:Paper.Lattice N)
variable (regular:Finset(Link(N*2).val))
variable (sites:Seed→Finset(NativeSite M.val))(r:ℝ)
variable (owner:originalFullSeedComponent851 sites r)
local notation "Pr"=>ActualFirstOriginalPhysicalPr432 N F B regular
local notation "kind"=>actualFirstOriginalPrKind432 N regular
local notation "anch"=>actualFirstOriginalPrAnchors432 N M L X cutFine cutMid regular
local notation "queries"=>generatedProfileRows sites r owner kind anch

theorem actualFirstOwnerHardOperandChart432
    (e:ActualFirstOriginalRegularLink432 N regular)
    (s:Seed)(hs:originalFullSeedOwner851 sites r s=owner)
    (x:NativeSite M.val)
    (hx:x∈actualFirstPhysicalPrRegularAnchors432 N M L cutFine cutMid e.val)
    (y:NativeSite M.val)(hy:y∈sites s)(hd:dist x y≤304*r):
    (Sum.inr (Sum.inr (Sum.inr (Sum.inl e))):Pr)∈queries ∧
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr e))):Pr)∈queries:=by
  classical
  constructor
  · apply (originalFullMandatoryQueryMem851 sites r kind anch owner _).mpr
    refine ⟨s,hs,x,?_,y,hy,?_⟩
    · simpa [actualFirstOriginalPrAnchors432] using hx
    · simpa [actualFirstOriginalPrKind432,OriginalShortMandatoryKind851.radius] using hd
  · apply (originalFullMandatoryQueryMem851 sites r kind anch owner _).mpr
    refine ⟨s,hs,x,?_,y,hy,?_⟩
    · simpa [actualFirstOriginalPrAnchors432] using hx
    · simpa [actualFirstOriginalPrKind432,OriginalShortMandatoryKind851.radius] using hd

end Step17Source.Occupied.Marked
