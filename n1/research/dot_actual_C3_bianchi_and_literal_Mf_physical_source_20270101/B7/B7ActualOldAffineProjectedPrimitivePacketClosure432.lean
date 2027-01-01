import B7ActualOldAffinePrimitivePotentialDiameter432
import B7ActualOldAffineNativeWindowRosterMidpoint432

/-! Direct actual affine projected packet dependency radius
glue. Keep copied, frozen, held, true Qbar, structural
columns and mean fields as original. Projection only used
for physical root cover; not a numerical new Z. Genuine
complete per-row actual containment is separate. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSelectedGramWindowBinding851
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
local notation "AP"=>ActualOldAffineReadPacket432 N M
local notation "Col"=>ActualOldFineCol432 N.val
local notation "Row"=>ActualOldAllChannelInputRow432 N M

/-- Complete projected endpoint set of one original affine
packet including full normalized copied Qbar reads, raw
frozen UF and literal columns/mean. The separate original
row guard/read metadata is not identified with this set. -/
def actualOldAffineProjectedPacket432(P:AP):Finset (NativeSite M.val):=
  let F:=P.copied∪P.frozen∪actualOldAffineQbarCopiedReads432 T P∪
    (P.columns∪P.mean).image Prod.fst
  let C:=P.held∪P.qbar
  (actualOldPhysicalLinkEndpoints432 F).image (nativeCenteredParent (m:=M.val) step.L)∪
  (actualOldPhysicalLinkEndpoints432 C).image toNativeSite

theorem actualOldAffineProjectedPacketUnion432(A B:AP):
    actualOldAffineProjectedPacket432 T (actualOldAffinePacketUnion432 A B)=
      actualOldAffineProjectedPacket432 T A∪actualOldAffineProjectedPacket432 T B:=by
  classical
  ext x
  simp [actualOldAffineProjectedPacket432,actualOldAffinePacketUnion432,
    actualOldAffineQbarCopiedReads432,actualOldPhysicalLinkEndpoints432,
    Finset.mem_union,Finset.mem_biUnion,Finset.mem_image] <;> aesop

theorem actualOldAffineProjectedPacketBiUnion432 {K:Type}(s:Finset K)(P:K→AP):
    actualOldAffineProjectedPacket432 T (actualOldAffinePacketBiUnion432 s P)=
      s.biUnion (fun k=>actualOldAffineProjectedPacket432 T (P k)):=by
  classical
  ext x
  simp [actualOldAffineProjectedPacket432,actualOldAffinePacketBiUnion432,
    actualOldAffineQbarCopiedReads432,actualOldPhysicalLinkEndpoints432,
    Finset.mem_union,Finset.mem_biUnion,Finset.mem_image] <;> aesop

variable (cutC:Paper.Lattice M)(R:ℕ){Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)(tc rsel:ℝ)

local notation "Arows" q=>Finset.univ.filter (fun a:Row=>
    actualOldAffineRowSelected432 T R sites r tree a=true ∧
      q∈actualOldAffineActivePotential432 T R sites r tree a)
local notation "RP" a=>actualOldAffinePacketUnion432
    (actualOldAffineFRead432 T cutC R sites r tree tc rsel a)
    (actualOldAffinePacketBiUnion432 (actualOldAffineActivePotential432 T R sites r tree a)
      (actualOldAffineLRead432 T R a))

/-- Exact actual source of primitive column projection:
one finite union of every genuinely possible selected row
same current chart. Nothing taken from evaluated nonzero
coefficients. -/
theorem actualOldAffineProjectedColumnPrimitive432(q:Col):
    actualOldAffineProjectedPacket432 T
      (actualOldAffineColumnPrimitiveRead432 T cutC R sites r tree tc rsel q)=
    (Arows q).biUnion (fun a=>actualOldAffineProjectedPacket432 T (RP a)):=by
  exact actualOldAffineProjectedPacketBiUnion432 T (Arows q) RP

theorem actualOldAffineProjectedColumnPrimitiveSubset432(q:Col)(X:Finset (NativeSite M.val))
    (hRow:∀a∈Arows q,actualOldAffineProjectedPacket432 T (RP a)⊆X):
    actualOldAffineProjectedPacket432 T
      (actualOldAffineColumnPrimitiveRead432 T cutC R sites r tree tc rsel q)⊆X:=by
  rw [actualOldAffineProjectedColumnPrimitive432]
  intro x hx
  obtain ⟨a,ha,hx⟩:=Finset.mem_biUnion.mp hx
  exact hRow a ha hx

variable {J:Type}[Fintype J][DecidableEq J](w:Windows J Col)

/-- Exact direct column-window projected source before
conversion to current packet; structural matrix/mean
queries include every actual own-window center/column
and all its complete primitive rows. -/
theorem actualOldAffineProjectedColumnWindowSubset432(q:Col)(X:Finset (NativeSite M.val))
    (hCol:∀q'∈actualOldAffineColumnWindowRoster432 w q,
      actualOldAffineProjectedPacket432 T
        (actualOldAffineColumnPrimitiveRead432 T cutC R sites r tree tc rsel q')⊆X):
    actualOldAffineProjectedPacket432 T
      (actualOldAffinePacketBiUnion432 (actualOldAffineColumnWindowRoster432 w q)
        (actualOldAffineColumnPrimitiveRead432 T cutC R sites r tree tc rsel))⊆X:=by
  rw [actualOldAffineProjectedPacketBiUnion432]
  intro x hx
  obtain ⟨q',hq',hx⟩:=Finset.mem_biUnion.mp hx
  exact hCol q' hq' hx
end
end Step17Source.Occupied.Marked
