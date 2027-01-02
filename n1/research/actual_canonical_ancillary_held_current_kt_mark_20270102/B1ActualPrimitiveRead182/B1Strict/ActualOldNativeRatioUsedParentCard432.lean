import ActualOldNativeRatioPhysicalReadCover432
import ActualOldNativeRatioPhysicalColumnBallCard432
/-! Same actual used coordinate embedding cardinal from the true
physical parent support. Ratio endpoint roster uses exactly the full
original ordered labels; every used endpoint parent is among their
literal read centers, with no arbitrary marginal coordinate set. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeFaceSelectorBall851
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1UsedCardN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1UsedCardM:NeZero M.val:=⟨M.ne_zero⟩
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "x"=>actualOldNativePhysicalColumnAnchor432 N M L
variable {I:Type}[DecidableEq I]

theorem actualOldNativeUsedParentCard432(hL:0<L)(hNM:N.val=L*M.val)(loc:I↪Col)
    (S:Finset I)(P:Finset (NativeSite M.val))(hP:∀i∈S,x (loc i)∈P):
    S.card≤(12*L^4)*P.card:=by
  classical
  let X:=S.image loc
  have hX:X.card=S.card:=Finset.card_image_of_injective _ loc.injective
  have hsub:X⊆P.biUnion (fun c=>Finset.univ.filter (fun q:Col=>nativeSupDist c (x q)≤0)):=by
    intro q hq
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hq
    exact Finset.mem_biUnion.mpr ⟨x (loc i),hP i hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [nativeSupSelf]⟩⟩
  calc
    S.card=X.card:=hX.symm
    _≤(P.biUnion (fun c=>Finset.univ.filter (fun q:Col=>nativeSupDist c (x q)≤0))).card:=Finset.card_le_card hsub
    _≤∑c∈P,(Finset.univ.filter (fun q:Col=>nativeSupDist c (x q)≤0)).card:=Finset.card_biUnion_le
    _≤∑c∈P,12*L^4:=Finset.sum_le_sum fun c _=>by simpa using actualOldNativeRatioPhysicalColumnBallCard432 N M L hL hNM c 0
    _=(12*L^4)*P.card:=by simp [Nat.mul_comm]

def actualOldNativeRatioUsedEndpoints432(F:Finset (RatioLabel Col I)):Finset I:=F.biUnion fun l=>(ratioEndpoints l).toFinset

def actualOldNativeRatioUsedCenters432(loc:I↪Col)(F:Finset (RatioLabel Col I)):Finset (NativeSite M.val):=
    F.biUnion (actualOldNativeRatioReadCenterSet432 N M L loc)

theorem actualOldNativeRatioUsedCenterMembership432(loc:I↪Col)(F:Finset (RatioLabel Col I))(i:I)
    (hi:i∈actualOldNativeRatioUsedEndpoints432 N F):x (loc i)∈actualOldNativeRatioUsedCenters432 N M L loc F:=by
  obtain ⟨l,hl,hi⟩:=Finset.mem_biUnion.mp hi
  apply Finset.mem_biUnion.mpr
  refine ⟨l,hl,Finset.mem_image.mpr ⟨loc i,?_,rfl⟩⟩
  apply List.mem_toFinset.mpr
  have hi':i∈ratioEndpoints l:=List.mem_toFinset.mp hi
  cases l with
  | linear j=>simp [ratioEndpoints] at hi';simp [ratioFullReads,hi']
  | quadratic j k a l=>simp [ratioEndpoints] at hi';rcases hi' with rfl|rfl <;> simp [ratioFullReads]

theorem actualOldNativeRatioUsedEndpointsCard432(hL:0<L)(hNM:N.val=L*M.val)(loc:I↪Col)(F:Finset (RatioLabel Col I)):
    (actualOldNativeRatioUsedEndpoints432 N F).card≤(12*L^4)*(actualOldNativeRatioUsedCenters432 N M L loc F).card:=
  actualOldNativeUsedParentCard432 N M L hL hNM loc _ _ (fun i hi=>actualOldNativeRatioUsedCenterMembership432 N M L loc F i hi)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeUsedParentCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioUsedCenterMembership432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioUsedEndpointsCard432
