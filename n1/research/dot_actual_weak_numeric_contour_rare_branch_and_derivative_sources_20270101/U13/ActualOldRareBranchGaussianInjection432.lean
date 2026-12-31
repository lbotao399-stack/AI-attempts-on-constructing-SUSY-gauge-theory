import ActualOldRareBranchCoordinateUnion432

/-! Exact branch event injection into the actual one Used
coordinate index required by original Eq12.9's native
Gaussian rare receiver. Determine active/inactive from the
fixed true chart BEFORE Z. If any designated physical link
is inactive the positive threshold joint event is empty.
Otherwise take its full three-color actual injection
deterministically. No per-sample choice or independence.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{I RR O E:Type}[Fintype I][DecidableEq I][Fintype RR]
  [Fintype O][Fintype E]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
local notation "Used"=>A.used
variable (R:ActualOldRareSelectedRead432 A (O:=O))
variable (S:ActualOldRareSelectedRead432 A (O:=E))
local notation "F"=>actualOldRareBranchEventUnion432 A R S

def actualOldRareBranchAllActive432:Prop:=
  ∀e∈F,∃i:I,(A.w.loc i).1=e

theorem actualOldRareBranchInactiveEventEmpty432(threshold:ℝ)(ht:0<threshold)
    (hNo:¬actualOldRareBranchAllActive432 A R S):
    ∀z:Used→ℝ,¬actualOldRareBranchEvent432 A R S threshold z:=by
  intro z hz
  apply hNo
  intro e he
  obtain ⟨i,hi⟩:=actualOldRareBranchLiveHasCoordinate432 A R S threshold ht z hz e he
  exact ⟨i.val,hi⟩

variable (hAllColor:∀e:Link N.val,(∃i:I,(A.w.loc i).1=e)→
  ∀c:Fin 3,∃i:I,A.w.loc i=(e,c))
variable (hActive:actualOldRareBranchAllActive432 A R S)

/-- The fixed physical event link/color roster, from the
actual all-color active subtype, maps into the exact Used
coordinates by the actual location embedding. -/
def actualOldRareBranchFullColorIndex432(q:(F:Type)×Fin 3):I:=
  Classical.choose (hAllColor q.1.val (hActive q.1.val q.1.property) q.2)

theorem actualOldRareBranchFullColorLoc432(q:(F:Type)×Fin 3):
    A.w.loc (actualOldRareBranchFullColorIndex432 A R S hAllColor hActive q)=(q.1.val,q.2):=
  Classical.choose_spec _

def actualOldRareBranchFullColorInjection432:((F:Type)×Fin 3)↪Used where
  toFun q:=⟨actualOldRareBranchFullColorIndex432 A R S hAllColor hActive q,
    actualOldRareBranchChosenComplete432 A R S q.1.val q.1.property _
      (congrArg Prod.fst (actualOldRareBranchFullColorLoc432 A R S hAllColor hActive q))⟩
  inj' q q' h:=by
    have he:=congrArg A.w.loc (congrArg Subtype.val h)
    rw [actualOldRareBranchFullColorLoc432,actualOldRareBranchFullColorLoc432] at he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg Prod.snd he)

local notation "emb"=>actualOldRareBranchFullColorInjection432 A R S hAllColor hActive

theorem actualOldRareBranchInjectionLoc432(q:(F:Type)×Fin 3):
    A.w.loc (emb q).val=(q.1.val,q.2):=
  actualOldRareBranchFullColorLoc432 A R S hAllColor hActive q

theorem actualOldRareBranchBlockMem432(e:F)(i:Used):
    (A.w.loc i.val).1=e.val↔∃c:Fin 3,emb (e,c)=i:=by
  constructor
  · intro hi
    refine ⟨(A.w.loc i.val).2,Subtype.ext (A.w.loc.injective ?_)⟩
    rw [actualOldRareBranchInjectionLoc432]
    exact Prod.ext hi.symm rfl
  · rintro ⟨c,rfl⟩
    exact congrArg Prod.fst (actualOldRareBranchInjectionLoc432 A R S hAllColor hActive (e,c))

theorem actualOldRareBranchBlockSquareEq432(z:Used→ℝ)(e:F):
    (actualOldOccupiedUsedNoiseRadius432 A z e.val)^2=
      ∑c:Fin 3,(z (emb (e,c)))^2:=by
  rw [actualOldRareBranchNoiseSquare432]
  let S0:Finset Used:=Finset.univ.filter (fun i=>(A.w.loc i.val).1=e.val)
  let f:Fin 3↪Used:=
    ⟨fun c=>emb (e,c),fun a b h=>congrArg Prod.snd (emb.injective h)⟩
  have hf:S0=Finset.univ.map f:=by
    ext i
    simp [S0,f,actualOldRareBranchBlockMem432 A R S hAllColor hActive e i]
  rw [←Finset.sum_filter,show Finset.univ.filter (fun i=>(A.w.loc i.val).1=e.val)=S0 from rfl,hf,Finset.sum_map]
  rfl

theorem actualOldRareBranchEqOriginalGaussianEvent432(threshold:ℝ)(ht:0≤threshold)(z:Used→ℝ):
    actualOldRareBranchEvent432 A R S threshold z↔
      ∀e:F,threshold^2≤∑c:Fin 3,(z (emb (e,c)))^2:=by
  constructor
  · intro h e
    rw [←actualOldRareBranchBlockSquareEq432]
    exact pow_le_pow_left₀ ht (h e.val e.property) 2
  · intro h e he
    have hs:=h ⟨e,he⟩
    rw [←actualOldRareBranchBlockSquareEq432] at hs
    have hr:0≤actualOldOccupiedUsedNoiseRadius432 A z e:=Real.sqrt_nonneg _
    nlinarith

end Step17Source.Occupied.Marked
