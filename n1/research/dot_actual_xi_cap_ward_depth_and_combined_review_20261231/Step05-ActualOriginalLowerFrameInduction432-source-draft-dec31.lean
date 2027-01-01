import Step05ActualOriginalPhysicalBoundaryMesh432

/-! Literal actual dimension induction on original periodic cell set.
Same fixed repaired physical V throughout. The actual local ratio
extension is the remaining supplier hFill; no prior fit for current
failed cell, no arbitrary geometry or alternate measure. -/
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
  ActualRepairReferenceCell851 ActualRepairReferenceSchedule851
  ActualFiniteSU2OverlapU01 ActualRepairCompactAngle851
  ActualGeneratedSeedGeometry851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

variable {H:ℕ}(r:ℕ)
variable (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
variable (originalCubes:Finset (PeriodicRect432 n H))
local notation "Cell" => ActualPeriodicCell432 r a originalCubes
local notation "Rank" => actualPeriodicDimensionRank432 r a originalCubes
local notation "Own" => actualVertexOwner432 r a originalCubes
local notation "Cpx" => actualPeriodicCellComplex432 r a originalCubes
local notation "Frame" => Cell→ActualFiniteSU2OverlapU01.Site n→SU2

/-- All true earlier adjusted cell fits and compatible physical vertex
owners, exactly the two induction invariants needed on fixed V. -/
def ActualLowerAdjustedState432 (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (V:ActualFiniteSU2OverlapU01.Config n)(k:ℕ)(K:ℝ)(g:Frame):Prop:=
  (∀d:Cell,Rank d<k→fit (Cpx G) V d (g d) K)∧
  (∀d:Cell,Rank d<k→∀x,
    periodicRectContains432 d.val (actualPhysicalVertexPoint432 x)→
      g d x=g (Own G x) x)

/-- Exact local geometric correction contract. Input f_D is original
preexisting entire lower-cell fit on V. Input g is previously adjusted
lower state, which already gives true boundaryFit via actual midpoint
owners. The output changes only current vertex values and agrees at
all true earlier-owner vertices. -/
def ActualFilledCellSupplier432 (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (V:ActualFiniteSU2OverlapU01.Config n)(d:Cell)(Kbefore Rfit Kafter:ℝ):Prop:=
  ∀g:Frame,ActualLowerAdjustedState432 r a originalCubes G V (Rank d) Kbefore g→
    ∀f:ActualFiniteSU2OverlapU01.Site n→SU2,fit (Cpx G) V d f Rfit→
    ∃F:ActualFiniteSU2OverlapU01.Site n→SU2,
      fit (Cpx G) V d F Kafter∧
      ∀x,periodicRectContains432 d.val (actualPhysicalVertexPoint432 x)→
        Own G x≠d→F x=g (Own G x) x

theorem actualVertexOwnerRankLe432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (d:Cell)(x:ActualFiniteSU2OverlapU01.Site n)
    (hx:periodicRectContains432 d.val (actualPhysicalVertexPoint432 x)):
    Rank (Own G x)≤Rank d:=by
  by_cases h:Own G x=d
  · rw [h]
  · exact ((actualVertexOwnerContained432 r a originalCubes G d x hx).2 h).le

theorem actualLowerAdjustedZero432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (V:ActualFiniteSU2OverlapU01.Config n)(K:ℝ):
    ∃g:Frame,ActualLowerAdjustedState432 r a originalCubes G V 0 K g:=by
  exact ⟨fun _ _=>1,⟨fun d hd=>False.elim (Nat.not_lt_zero _ hd),
    fun d hd=>False.elim (Nat.not_lt_zero _ hd)⟩⟩

/-- Add all actual cells of dimension k simultaneously. Earlier
owner frames stay exactly unchanged; no cross-dependence among
same-dimensional cells because any different vertex owner is
strictly lower. -/
theorem actualLowerAdjustedSucc432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (V:ActualFiniteSU2OverlapU01.Config n)(k:ℕ)(Kbefore Rfit Kafter:ℝ)
    (hK:Kbefore≤Kafter)(g:Frame)
    (hg:ActualLowerAdjustedState432 r a originalCubes G V k Kbefore g)
    (hOld:∀d:Cell,Rank d=k→∃f:ActualFiniteSU2OverlapU01.Site n→SU2,
      fit (Cpx G) V d f Rfit)
    (hFill:∀d:Cell,Rank d=k→
      ActualFilledCellSupplier432 r a originalCubes G V d Kbefore Rfit Kafter):
    ∃g':Frame,ActualLowerAdjustedState432 r a originalCubes G V (k+1) Kafter g':=by
  classical
  have hNew:∀d:Cell,Rank d=k→∃F:ActualFiniteSU2OverlapU01.Site n→SU2,
      fit (Cpx G) V d F Kafter∧
      ∀x,periodicRectContains432 d.val (actualPhysicalVertexPoint432 x)→
        Own G x≠d→F x=g (Own G x) x:=by
    intro d hd
    obtain ⟨f,hf⟩:=hOld d hd
    have hState:ActualLowerAdjustedState432 r a originalCubes G V (Rank d) Kbefore g:=by rwa [hd]
    exact hFill d hd g hState f hf
  let g':Frame:=fun d=>if hd:Rank d=k then Classical.choose (hNew d hd) else g d
  refine ⟨g',?_,?_⟩
  · intro d hd
    by_cases he:Rank d=k
    · unfold g';rw [dif_pos he]
      exact (Classical.choose_spec (hNew d he)).1
    · have hlt:Rank d<k:=by omega
      have ho:=hg.1 d hlt
      intro e he'
      exact (by simpa [g',he] using ho e he').trans hK
  · intro d hd x hx
    by_cases he:Rank d=k
    · by_cases ho:Own G x=d
      · rw [ho]
      · have hlt:Rank (Own G x)<k:=by
          have hh:=(actualVertexOwnerContained432 r a originalCubes G d x hx).2 ho
          rwa [he] at hh
        have hn:Rank (Own G x)≠k:=by omega
        unfold g'
        rw [dif_pos he,dif_neg hn]
        exact (Classical.choose_spec (hNew d he)).2 x hx ho
    · have hlt:Rank d<k:=by omega
      have hOwner:=actualVertexOwnerRankLe432 r a originalCubes G d x hx
      have hn:Rank (Own G x)≠k:=by omega
      simpa [g',he,hn] using hg.2 d hlt x hx

/-- Exact hGeom's actual prior-fit input for all d<current rank.
No fit for current failed c is required, only local correction at
earlier dimensions (at most 3). K is the fixed dimensionwise
envelope obtained by original finite boundary constants. -/
theorem actualPriorFitBoundary432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (V:ActualFiniteSU2OverlapU01.Config n)(c:Cell)
    (K R:ℕ→ℝ)(hK:∀k,K k≤K(k+1))
    (hOld:∀d:Cell,Rank d<Rank c→passes (Cpx G) V d (R (Rank d)))
    (hFill:∀d:Cell,Rank d<Rank c→
      ActualFilledCellSupplier432 r a originalCubes G V d
        (K (Rank d)) (R (Rank d)) (K (Rank d+1))):
    ∃F:ActualFiniteSU2OverlapU01.Site n→SU2,
      boundaryFit (Cpx G) V c F (K (Rank c)):=by
  have hAll:∀k,k≤Rank c→∃g:Frame,
      ActualLowerAdjustedState432 r a originalCubes G V k (K k) g:=by
    intro k
    induction k with
    | zero => intro _;exact actualLowerAdjustedZero432 r a originalCubes G V (K 0)
    | succ k ih =>
      intro hk
      obtain ⟨g,hg⟩:=ih (by omega)
      have hold:∀d:Cell,Rank d=k→∃f:ActualFiniteSU2OverlapU01.Site n→SU2,
          fit (Cpx G) V d f (R k):=by
        intro d hd
        have hh:=hOld d (by omega)
        simpa [passes,hd] using hh
      have hfill:∀d:Cell,Rank d=k→
          ActualFilledCellSupplier432 r a originalCubes G V d (K k) (R k) (K(k+1)):=by
        intro d hd
        simpa [hd] using hFill d (by omega)
      exact actualLowerAdjustedSucc432 r a originalCubes G V k (K k) (R k) (K(k+1))
        (hK k) g hg hold hfill
  obtain ⟨g,hg⟩:=hAll (Rank c) le_rfl
  exact ⟨actualOwnerAssembledFrame432 r a originalCubes G g,
    actualAssembledPhysicalBoundaryFit432 r a originalCubes G V c (K (Rank c)) g hg.1 hg.2⟩

/-- Actual dimension-zero correction is vacuous: no strictly lower
vertex owner exists; keep original own frame. No empty mesh cone. -/
theorem actualZeroCellFill432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (V:ActualFiniteSU2OverlapU01.Config n)(d:Cell)
    (Kbefore Rfit Kafter:ℝ)(hd:Rank d=0)(hR:Rfit≤Kafter):
    ActualFilledCellSupplier432 r a originalCubes G V d Kbefore Rfit Kafter:=by
  intro _ _ f hf
  refine ⟨f,fun e he=>(hf e he).trans hR,?_⟩
  intro x hx hne
  have hlt:=(actualVertexOwnerContained432 r a originalCubes G d x hx).2 hne
  rw [hd] at hlt
  omega


/-- Exact original hGeom input, with same repaired-reference field
and physically ordered original net. All earlier actual dimension
fits are consumed, not a claimed fit for current cell. -/
theorem actualOriginalGeomFromPriorFills432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (U:ActualFiniteSU2OverlapU01.Config n)(a0 ε:ℝ)
    (K R:ℕ→ℝ)(hK:∀k,K k≤K(k+1))
    (hMargin:∀k,K k≤R k-2*ε)(s:Finset SU2)
    (hnet:∀u:SU2,∃v∈s,chord (u*v⁻¹)≤ε)
    (hFill:∀V:ActualFiniteSU2OverlapU01.Config n,∀d:Cell,Rank d<4→
      ActualFilledCellSupplier432 r a originalCubes G V d
        (K (Rank d)) (R (Rank d)) (K (Rank d+1)))
    (hRank:∀c:Cell,Rank c≤4)
    (g0:Frames n Cell)(c:Cell)
    (_:¬passes (Cpx G) U c a0)
    (hOld:∀d:Cell,Rank d<Rank c→
      passes (Cpx G) (repairedReference (Cpx G) U a0 g0) d (R (Rank d))):
    ∃f∈actualOriginalPhysicalOrderedCellNet432 r a originalCubes s c,
      boundaryFit (Cpx G) (repairedReference (Cpx G) U a0 g0) c f (R (Rank c)):=by
  let V:=repairedReference (Cpx G) U a0 g0
  obtain ⟨F,hF⟩:=actualPriorFitBoundary432 r a originalCubes G V c K R hK hOld
    (fun d hd=>hFill V d (hd.trans_le (hRank c)))
  apply actualOriginalOrderedCellNetCandidate432 r a originalCubes G V c (R (Rank c)) ε s hnet
  exact ⟨F,fun e he hb=>(hF e he hb).trans (hMargin (Rank c))⟩


#print axioms actualLowerAdjustedSucc432
#print axioms actualPriorFitBoundary432
end
end XuGap.ActualRepairRectCuts432
