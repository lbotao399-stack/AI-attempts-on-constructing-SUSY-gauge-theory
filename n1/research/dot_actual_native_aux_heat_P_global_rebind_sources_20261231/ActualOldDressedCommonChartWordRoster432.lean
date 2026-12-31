import ActualOldCumulativeDressedDuhamelWords432
import ActualOldLaterChartUniformCompleteChoices432

/-! Literal complete numbered dressed comparison word roster
on common allowed charts. A region list is its actual selected
rotation/conjugation/number-tail set (with multiplicity).
Expand their true reversed ordered product before CAR.
Per-term price from the actual same-time monomial simplex,
not a sup of a collapsed signed comparison. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {F Read Chart:Type}[Fintype F][DecidableEq F][LinearOrder F]

structure ActualOldPricedNumberedWord432(F Read Chart:Type) where
  word:Chart→ActualOldDuhamelReadWord432 F Read
  raw:List (SignedSlot F)
  rawEq:∀z,(word z).term.2=raw
  price:ℝ
  bound:∀z,‖(word z).term.1‖≤price

def actualOldPricedWordJoin432
    (a b:ActualOldPricedNumberedWord432 F Read Chart)(z0:Chart):
    ActualOldPricedNumberedWord432 F Read Chart where
  word z:=actualOldDuhamelReadWordJoin432 (a.word z) (b.word z)
  raw:=a.raw++b.raw
  rawEq z:=by simp [actualOldDuhamelReadWordJoin432,actualComparisonTermJoin432,a.rawEq,b.rawEq]
  price:=a.price*b.price
  bound z:=by
    change ‖(a.word z).term.1*(b.word z).term.1‖≤a.price*b.price
    rw [norm_mul]
    exact mul_le_mul (a.bound z) (b.bound z) (norm_nonneg _)
      ((norm_nonneg _).trans (a.bound z0))

def actualOldPricedDuhamelExpansion432 (z0:Chart):
    List (List (ActualOldPricedNumberedWord432 F Read Chart))→
      List (ActualOldPricedNumberedWord432 F Read Chart)
  | []=>[⟨fun _=>⟨(1,[]),[]⟩,[],fun _=>rfl,1,fun _=>by simp⟩]
  | u::w=>u.flatMap fun t=>(actualOldPricedDuhamelExpansion432 z0 w).map
      (actualOldPricedWordJoin432 t · z0)

theorem actualOldPricedDuhamelExpansion_read432
    (z0 z:Chart)(regions:List (List (ActualOldPricedNumberedWord432 F Read Chart))):
    (actualOldPricedDuhamelExpansion432 z0 regions).map (fun t=>t.word z)=
      actualOldDuhamelReadWordExpansion432 (regions.map (fun r=>r.map (fun t=>t.word z))):=by
  induction regions with
  | nil=>rfl
  | cons u w ih=>
    simp only [actualOldPricedDuhamelExpansion432,actualOldDuhamelReadWordExpansion432,
      List.map_cons,List.map_flatMap,List.flatMap_map,List.map_map]
    apply List.flatMap_congr_left
    intro t _
    simpa only [actualOldPricedWordJoin432,List.map_map,Function.comp_def] using
      congrArg (List.map (actualOldDuhamelReadWordJoin432 (t.word z))) ih

/-- Direct actual selected dressed region term. Choice data is
dependent on the genuine actual newest/older path banks; each
per-term raw/sign/price receipt is on that numbered choice. -/
def actualOldPricedDressedRegionWord432
    (A1 A0:Chart→PathMatrix F F)
    (shape:∀z i j,(A1 z).Path i j≃(A0 z).Path i j)
    (r1:∀z,ActualPathReadRegistry432 (A1 z) Read)
    (r0:∀z,ActualPathReadRegistry432 (A0 z) Read)
    (R:Chart→ActualOldSelectedDuhamelRegion432 F Read)
    (J:Matrix F F ℂ)
    (p:∀z,ActualOldDressedRegionChoice432 (R z) J (A1 z))
    (raw:List (SignedSlot F))(price:ℝ)
    (hRaw:∀z,(actualOldDressedRegionWord432 (shape z) (r1 z) (r0 z) (R z) J (p z)).term.2=raw)
    (hPrice:∀z,‖(actualOldDressedRegionWord432 (shape z) (r1 z) (r0 z) (R z) J (p z)).term.1‖≤price):
    ActualOldPricedNumberedWord432 F Read Chart:=
  ⟨fun z=>actualOldDressedRegionWord432 (shape z) (r1 z) (r0 z) (R z) J (p z),
    raw,hRaw,price,hPrice⟩

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "ORead" => OldPhysicalRead (N:=N)(M:=M)
variable [LinearOrder (Slot N.val)]

/-- Exact consumer roster, enumerating all complete chosen
products by their original List position, not resulting
raw word equality. The input region order is chronological. -/
def actualOldDressedCommonChartWords432
    (z0:Chart)
    (regions:List (List (ActualOldPricedNumberedWord432 (Slot N.val) ORead Chart))):
    ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart):=
  let L:=actualOldPricedDuhamelExpansion432 z0 regions.reverse
  { count:=L.length
    word:=fun i z=>(L.get i).word z
    raw:=fun i=>(L.get i).raw
    rawEq:=fun i z=>(L.get i).rawEq z
    price:=fun i=>(L.get i).price
    priceBound:=fun i z=>(L.get i).bound z }

/-- Its actual complete list at a chart is exactly the original
dressed complete Duhamel expansion in reverse region order.
No canonical CAR read or absolute sum has occurred yet. -/
theorem actualOldDressedCommonChartWords_read432
    (z0 z:Chart)
    (regions:List (List (ActualOldPricedNumberedWord432 (Slot N.val) ORead Chart))):
    List.ofFn (fun i=>(actualOldDressedCommonChartWords432 z0 regions).word i z)=
      actualOldDressedWholeReadWordRoster432
        (regions.map (fun r=>r.map (fun t=>t.word z))):=by
  unfold actualOldDressedCommonChartWords432 actualOldDressedWholeReadWordRoster432
  rw [←List.map_reverse]
  let L:=actualOldPricedDuhamelExpansion432 z0 regions.reverse
  change List.ofFn (fun i=>(L.get i).word z)=_
  rw [←List.map_ofFn,List.ofFn_get]
  exact actualOldPricedDuhamelExpansion_read432 z0 z regions.reverse

end
end Step17Source.Occupied.Marked
