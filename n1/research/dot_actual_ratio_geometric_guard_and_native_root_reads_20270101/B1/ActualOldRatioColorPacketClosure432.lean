import ActualOldRatioPhysicalColorNestedRead432

/-! Direct full padded column-source union for the literal
nested B7 ratio read. All physical columns of a fixed
link have exactly the same actual padded-column packet.
The closure is invariant when its source columns only
change scalar colors. It adds NO standardized Gaussian Z.
Actual extra/guard/selector metadata remains separate.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{I Seed J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype Seed]
  [Fintype J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (R:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
variable (cutC:Paper.Lattice M)(w0:Windows J (ActualOldFineCol432 N.val))(tc rsel:ℝ)
local notation "Col"=>ActualOldFineCol432 N.val
local notation "Packet"=>ActualOldCurrentReadPacket432 N.val M.val J
local notation "P" q=>actualOldAffinePaddedColumnFullCurrent432 T R sites r tree cutC w0 tc rsel q

/-- Generic finite union over one genuine physical
projection. The proof uses only membership and the actual
color-blind packet equality already established. -/
theorem actualOldPhysicalProjectedBiUnionEq432{D:Type}[DecidableEq D]
    (A B:Finset Col)(f:Col→Finset D)
    (hPhysical:A.image Prod.fst=B.image Prod.fst)
    (hF:∀q q':Col,q.1=q'.1→f q=f q'):
    A.biUnion f=B.biUnion f:=by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨q,hq,hfd⟩:=Finset.mem_biUnion.mp hd
    have hq0:q.1∈A.image Prod.fst:=Finset.mem_image.mpr ⟨q,hq,rfl⟩
    rw [hPhysical] at hq0
    obtain ⟨q',hq',he⟩:=Finset.mem_image.mp hq0
    exact Finset.mem_biUnion.mpr ⟨q',hq',by simpa [hF q q' he.symm] using hfd⟩
  · intro hd
    obtain ⟨q,hq,hfd⟩:=Finset.mem_biUnion.mp hd
    have hq0:q.1∈B.image Prod.fst:=Finset.mem_image.mpr ⟨q,hq,rfl⟩
    rw [←hPhysical] at hq0
    obtain ⟨q',hq',he⟩:=Finset.mem_image.mp hq0
    exact Finset.mem_biUnion.mpr ⟨q',hq',by simpa [hF q q' he.symm] using hfd⟩

/-- Same full actual padded column read closure represented
as a single componentwise union. The caller's original
fold of the same packet union is merely this finite union. -/
def actualOldRatioPaddedColumnUnion432(Q:Finset Col):Packet:=
  {raw:=Q.biUnion fun q=>(P q).raw,
   held:=Q.biUnion fun q=>(P q).held,
   columns:=Q.biUnion fun q=>(P q).columns,
   z:=∅,
   siteTags:=Q.biUnion fun q=>(P q).siteTags,
   bondTags:=Q.biUnion fun q=>(P q).bondTags}

theorem actualOldRatioPaddedColumnUnionColorBlind432(Q Q':Finset Col)
    (h:Q.image Prod.fst=Q'.image Prod.fst):
    actualOldRatioPaddedColumnUnion432 T R sites r tree cutC w0 tc rsel Q=
      actualOldRatioPaddedColumnUnion432 T R sites r tree cutC w0 tc rsel Q':=by
  unfold actualOldRatioPaddedColumnUnion432
  congr 1 <;> first
    | rfl
    | apply actualOldPhysicalProjectedBiUnionEq432 Q Q' _ h
      intro q q' he
      rw [actualOldRatioPaddedColumnPacketColorBlind432 T R sites r tree cutC w0 tc rsel q q' he]

theorem actualOldRatioPaddedColumnCenterMem432(q:Col):
    q∈(P q).columns:=by
  unfold actualOldAffinePaddedColumnFullCurrent432 actualOldCurrentReadPacketUnion432
  exact Finset.mem_union_right _
    ((actualOldReversePhysicalAllWindows432 (N:=N) step.L r).center q)

theorem actualOldRatioCoreColumnsAbsorbed432(Q:Finset Col):
    Q⊆(actualOldRatioPaddedColumnUnion432 T R sites r tree cutC w0 tc rsel Q).columns:=by
  intro q hq
  exact Finset.mem_biUnion.mpr ⟨q,hq,actualOldRatioPaddedColumnCenterMem432 T R sites r tree cutC w0 tc rsel q⟩

/-- Literal original core columns from the actual
ratio label become the same full padded-column packet
whenever the whole chain's physical projected full and
left-root lists agree. Explicit standardized Z endpoints
are NOT included in this equality. -/
theorem actualOldRatioNestedPaddedPacketColorBlind432
    (loc:J↪Col)(a b:RatioLabel Col J)
    (hFull:((ratioFullReads loc a).toFinset.image Prod.fst)=
      ((ratioFullReads loc b).toFinset.image Prod.fst))
    (hLeft:((actualOldRatioLeftGramPositions432 loc a).toFinset.image Prod.fst)=
      ((actualOldRatioLeftGramPositions432 loc b).toFinset.image Prod.fst)):
    actualOldRatioPaddedColumnUnion432 T R sites r tree cutC w0 tc rsel
      (actualOldRatioFullNestedColumns432 T R sites r tree loc a)=
    actualOldRatioPaddedColumnUnion432 T R sites r tree cutC w0 tc rsel
      (actualOldRatioFullNestedColumns432 T R sites r tree loc b):=
  actualOldRatioPaddedColumnUnionColorBlind432 T R sites r tree cutC w0 tc rsel _ _
    (actualOldRatioNestedColumnsPhysicalColorBlind432 T R sites r tree loc a b hFull hLeft)

end
end Step17Source.Occupied.Marked
