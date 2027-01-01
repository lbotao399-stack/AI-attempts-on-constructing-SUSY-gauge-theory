import ActualOldPhysicalRatioFullInteriorColorChain432

/-! Correct arbitrary-list extension of the n=2 color
algebra. The original RatioLabel quadratic i j x l has
n=1+l.length E factors, then G, hence n+2 color positions.
Here the list contains those n+1 adjacent actual physical
matrix blocks, with the corresponding next-node orthogonal
color frame. Repeated physical nodes preserve their exact
numbered occurrences. Source-only, native unreplayed. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open Matrix
open scoped Matrix BigOperators
noncomputable section
local notation "I"=>Fin 3
local notation "Mat"=>Matrix I I ℝ

/-- One record per actual adjacent ordered factor: its
real 3×3 block and the next physical coordinate rotation.
The last factor is the actual terminal Gram block. -/
def actualOldRatioChainMatrices432(L:List (Mat×Mat)):List Mat:=
  L.map Prod.fst

def actualOldRatioChainLastRotation432(O:Mat):List (Mat×Mat)→Mat
  | []=>O
  | k::L=>actualOldRatioChainLastRotation432 k.2 L

def actualOldRatioChainMovedMatrices432(O:Mat):List (Mat×Mat)→List Mat
  | []=>[]
  | k::L=>(O*k.1*k.2.transpose)::actualOldRatioChainMovedMatrices432 k.2 L

def actualOldRatioChainOrthogonal432(O:Mat)(L:List (Mat×Mat)):Prop:=
  O.transpose*O=1∧O*O.transpose=1∧
    ∀k∈L,k.2.transpose*k.2=1∧k.2*k.2.transpose=1

theorem actualOldRatioChainMovedProd432(O:Mat)(L:List(Mat×Mat))
    (h:actualOldRatioChainOrthogonal432 O L):
    (actualOldRatioChainMovedMatrices432 O L).prod=
      O*(actualOldRatioChainMatrices432 L).prod*
        (actualOldRatioChainLastRotation432 O L).transpose:=by
  induction L generalizing O with
  | nil=>
    simpa [actualOldRatioChainMovedMatrices432,actualOldRatioChainMatrices432,
      actualOldRatioChainLastRotation432] using h.2.1.symm
  | cons k L ih=>
    have hk:=h.2.2 k (by simp)
    have hL:actualOldRatioChainOrthogonal432 k.2 L:=
      ⟨hk.1,hk.2,fun q hq=>h.2.2 q (by simp [hq])⟩
    simp only [actualOldRatioChainMovedMatrices432,actualOldRatioChainMatrices432,
      List.map_cons,List.prod_cons,actualOldRatioChainLastRotation432]
    rw [ih k.2 hL]
    calc
      _=O*k.1*(k.2.transpose*k.2)*(L.map Prod.fst).prod*
        (actualOldRatioChainLastRotation432 k.2 L).transpose:=by noncomm_ring
      _=_:=by rw [hk.1];simp [Matrix.mul_assoc]

/-- Complete finite numbered colors on a list of adjacent
matrix blocks. Every real edge factor appears once at its
own ordered position. Both endpoint colors are included. -/
def actualOldFullRatioListColorTerm432(L:List Mat)(z w:I→ℝ)
    (c:Fin(L.length+1)→I):ℝ:=
  z(c 0)*(∏k:Fin L.length,(L.get k) (c k.castSucc) (c k.succ))*w(c (Fin.last L.length))

theorem actualOldFullRatioListColorTermSum432(L:List Mat)(z w:I→ℝ):
    (∑c:Fin(L.length+1)→I,actualOldFullRatioListColorTerm432 L z w c)=
      dotProduct z (L.prod*ᵥw):=by
  classical
  induction L generalizing z with
  | nil=>
    simp [actualOldFullRatioListColorTerm432,dotProduct,Matrix.one_mulVec,
      Fin.sum_univ_one,Fin.forall_fin_one]
  | cons A L ih=>
    let E:(Fin((A::L).length+1)→I)≃I×(Fin(L.length+1)→I):=
      {toFun:=fun c=>(c 0,Fin.tail c)
       invFun:=fun p=>Fin.cons p.1 p.2
       left_inv:=Fin.cons_self_tail
       right_inv:=by rintro ⟨a,c⟩;simp}
    rw [←E.symm.sum_comp,Fintype.sum_prod_type]
    calc
      _=∑a:I,∑c:Fin(L.length+1)→I,z a*actualOldFullRatioListColorTerm432 L
          (fun b=>A a b) w c:=by
        apply Finset.sum_congr rfl;intro a _
        apply Finset.sum_congr rfl;intro c _
        simp [actualOldFullRatioListColorTerm432,E,Fin.prod_univ_succ,List.get_cons_zero,
          List.get_cons_succ,mul_assoc]
      _=∑a:I,z a*dotProduct (fun b=>A a b) (L.prod*ᵥw):=by
        simp_rw [←Finset.mul_sum,ih]
      _=_:=by simp [dotProduct,Matrix.mulVec,Matrix.mulVec_mulVec]

theorem actualOldRatioChainMovedLength432(O:Mat)(L:List(Mat×Mat)):
    (actualOldRatioChainMovedMatrices432 O L).length=L.length:=by
  induction L generalizing O with
  | nil=>rfl
  | cons k L ih=>simp [actualOldRatioChainMovedMatrices432,ih]

theorem actualOldFullRatioListColorSumMove432(O:Mat)(L:List(Mat×Mat))
    (h:actualOldRatioChainOrthogonal432 O L)(z w:I→ℝ):
    let Olast:=actualOldRatioChainLastRotation432 O L
    let A:=actualOldRatioChainMatrices432 L
    let A':=actualOldRatioChainMovedMatrices432 O L
    (∑c:Fin(A'.length+1)→I, actualOldFullRatioListColorTerm432 A' (O*ᵥz) (Olast*ᵥw) c)=
      ∑c:Fin(A.length+1)→I,actualOldFullRatioListColorTerm432 A z w c:=by
  intro Olast A A'
  simp_rw [actualOldFullRatioListColorTermSum432]
  have hlast:Olast.transpose*Olast=1:=by
    induction L generalizing O with
    | nil=>exact h.1
    | cons k L ih=>
      exact ih k.2 ⟨(h.2.2 k (by simp)).1,(h.2.2 k (by simp)).2,
        fun q hq=>h.2.2 q (by simp [hq])⟩
  rw [actualOldRatioChainMovedProd432 O L h]
  have he:(O*A.prod*Olast.transpose)*ᵥ(Olast*ᵥw)=O*ᵥ(A.prod*ᵥw):=by
    simp [←Matrix.mulVec_mulVec,Matrix.mul_assoc,←Matrix.mul_assoc Olast.transpose Olast,hlast]
  rw [he]
  exact actualOldPhysicalRatioLinearColorSum432 O h.1 z (A.prod*ᵥw)

/-- Number of original scalar-color occurrence choices
for actual n+1 adjacent factors: all n+2 node colors.
No n=2 specialization or deduplication of repeated nodes. -/
theorem actualOldRatioListColorCard432(L:List Mat):
    Fintype.card (Fin(L.length+1)→I)=3^(L.length+1):=by
  simp [Fintype.card_fun]

end
end XuGap.ActualGeneratedComponentIntegrated851
