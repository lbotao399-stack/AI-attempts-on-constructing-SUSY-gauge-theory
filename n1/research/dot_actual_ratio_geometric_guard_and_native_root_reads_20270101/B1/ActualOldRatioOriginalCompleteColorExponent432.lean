import ActualOldRatioOriginalOrderedChainCoefficient432

/-! Actual immutable ratio original full COLOR FIBER exponent
read (not individual selected Mayer covariance). Use original
active endpoint colors, arbitrary ordered x::l path and full
Gram/defect, exact true ratioExponent. The complete original
label family still must be admitted before graph/outer.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualSelectedWindowMean851 XuGap.ActualFiniteSU2OverlapU01
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {N:ℕ+}{I:Type}[Fintype I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Col"=>Link N.val×Fin 3
local notation "Mat"=>Matrix (Fin 3) (Fin 3) ℝ
local notation "Color" l=>ActualOldRatioFullColorResolution432 l

/-- Exact physical ordered color word from the literal
original label fiber: first endpoint, first E node, rest
in their original order, final endpoint. -/
def actualOldRatioOrderedColorResolution432(l:List Col)(c:Color l):
    Fin(l.length+3)→Fin 3:=
  Fin.cons c.1 (Fin.cons c.2.2.1 (Fin.snoc c.2.2.2 c.2.1))

def actualOldRatioOrderedColorResolutionEquiv432(l:List Col):
    Color l≃(Fin(l.length+3)→Fin 3) where
  toFun:=actualOldRatioOrderedColorResolution432 l
  invFun c:=(c 0,c (Fin.last (l.length+2)),Fin.tail c 0,
    Fin.init (Fin.tail (Fin.tail c)))
  left_inv c:=by
    rcases c with ⟨a,b,d,e⟩
    simp [actualOldRatioOrderedColorResolution432,Fin.tail_cons,Fin.cons_last,Fin.snoc_last,Fin.init_snoc]
  right_inv c:=by
    unfold actualOldRatioOrderedColorResolution432
    funext k
    refine Fin.cases ?_ (fun k=>?_ ) k
    · rfl
    · refine Fin.cases ?_ (fun k=>?_ ) k
      · rfl
      · refine Fin.lastCases ?_ (fun k=>?_ ) k
        · simp [Fin.snoc_last]
        · simp [Fin.init,Fin.tail,Fin.snoc_castSucc]

theorem actualOldRatioBlockEntryProductOfFn432(A:List Mat)
    (c:Fin(A.length+1)→Fin 3):
    actualOldRatioOrderedBlockEntryProd432 A (List.ofFn c)=
      ∏k:Fin A.length,(A.get k) (c k.castSucc) (c k.succ):=by
  induction A with
  | nil=>simp [actualOldRatioOrderedBlockEntryProd432]
  | cons B Bs ih=>
    rw [List.ofFn_succ]
    rw [List.ofFn_succ]
    rw [actualOldRatioOrderedBlockEntryProd432,Fin.prod_univ_succ]
    congr 1
    simpa [List.ofFn_succ,Fin.tail] using ih (Fin.tail c)

variable (loc:I↪Col)
variable (hColor:∀i:I,∀c:Fin 3,∃j:I,loc j=((loc i).1,c))
variable (A:Matrix Col Col ℝ)(O:NativeWindowRoster Col)(source:Col→ℝ)
variable (β:ℂ)(g:ℝ)(z:I→ℝ)
local notation "E"=>A*actualSymCovariance A O-1
local notation "Q" i j x l c=>actualOldRatioQuadraticColorVariant432 loc hColor i j x l c
local notation "Blocks" i j x l=>actualOldRatioPhysicalFactorList432 A E (loc i).1 (loc j).1 ((x::l).map Prod.fst)

def actualOldRatioEndpointBlockValue432(i:I):Fin 3→ℝ:=
  fun c=>z(actualOldRatioEndpointColor432 loc hColor i c)

theorem actualOldRatioOriginalCompleteColorTermRead432
    (i j:I)(x:Col)(l:List Col)(c:Color l):
    let B:=Blocks i j x l
    let hL:B.length+1=l.length+3:=by
      simp [B,actualOldRatioPhysicalFactorListLength432];omega
    let d:Fin(B.length+1)→Fin 3:=
      fun k=>actualOldRatioOrderedColorResolution432 l c (k.cast hL)
    ratioExponent A O source β g loc z (Q i j x l c)=
      (β*(g:ℂ)^2/2)*(actualOldFullRatioListColorTerm432 B
        (actualOldRatioEndpointBlockValue432 loc hColor z i)
        (actualOldRatioEndpointBlockValue432 loc hColor z j) d:ℝ):=by
  intro B hL d
  obtain ⟨a,b,xC,lC⟩:=c
  rw [actualOldRatioQuadraticColorVariant432,
    actualOldRatioOriginalQuadraticExponentPhysicalRead432]
  have hPhysical:
      (actualOldRatioEndpointColor432 loc hColor i a |> loc).1=(loc i).1∧
      (actualOldRatioEndpointColor432 loc hColor j b |> loc).1=(loc j).1:=by
    simp [actualOldRatioEndpointColorLoc432]
  have hList:
      ((x.1,xC)::actualOldRatioColoredRest432 l lC).map Prod.fst=(x::l).map Prod.fst:=by
    simp [actualOldRatioColoredRestPhysical432]
  rw [hPhysical.1,hPhysical.2,hList]
  have hWord:actualOldRatioOriginalColorWord432
      (loc(actualOldRatioEndpointColor432 loc hColor i a))
      (loc(actualOldRatioEndpointColor432 loc hColor j b))
      ((x.1,xC)::actualOldRatioColoredRest432 l lC)=List.ofFn d:=by
    simp [d,actualOldRatioOriginalColorWord432,actualOldRatioOrderedColorResolution432,
      actualOldRatioEndpointColorLoc432,actualOldRatioColoredRest432,List.ofFn_succ,
      List.ofFn_snoc]
  rw [hWord,actualOldRatioBlockEntryProductOfFn432]
  simp [actualOldFullRatioListColorTerm432,actualOldRatioEndpointBlockValue432,d,
    actualOldRatioOrderedColorResolution432,Fin.snoc_last,mul_assoc]

theorem actualOldRatioOriginalCompleteColorExponentSum432
    (i j:I)(x:Col)(l:List Col):
    (∑c:Color l,ratioExponent A O source β g loc z (Q i j x l c))=
      (β*(g:ℂ)^2/2)*
      (dotProduct (actualOldRatioEndpointBlockValue432 loc hColor z i)
        ((Blocks i j x l).prod*ᵥ(actualOldRatioEndpointBlockValue432 loc hColor z j)):ℂ):=by
  let B:=Blocks i j x l
  have hL:B.length+1=l.length+3:=by
    simp [B,actualOldRatioPhysicalFactorListLength432];omega
  let e:(Color l)≃(Fin(B.length+1)→Fin 3):=
    (actualOldRatioOrderedColorResolutionEquiv432 l).trans
      (Equiv.arrowCongr (finCongr hL).symm (Equiv.refl (Fin 3)))
  simp_rw [actualOldRatioOriginalCompleteColorTermRead432 loc hColor A O source β g z i j x l]
  rw [←Finset.mul_sum]
  congr 1
  rw [←e.sum_comp]
  exact_mod_cast actualOldFullRatioListColorTermSum432 B
    (actualOldRatioEndpointBlockValue432 loc hColor z i)
    (actualOldRatioEndpointBlockValue432 loc hColor z j)

end
end Step17Source.Occupied.Marked
