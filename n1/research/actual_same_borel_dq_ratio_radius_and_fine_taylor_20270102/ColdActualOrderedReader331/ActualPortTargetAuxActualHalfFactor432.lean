import ActualPortTargetAuxPastSplit432
import ActualPortCenteredContactHalfFactor432
import ActualPortCenteredContactPastSupport432
/-! Actual strict past versus its actual physical complement.
Auxiliary charge is same-site, so normalized reference read factors
over the two literal supports. The exterior shuffle sign is retained
and vanishes only for surviving even auxiliary words. No independent
within-half draws or factorization of final interacting measure. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
noncomputable section
set_option maxHeartbeats 1000000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
local instance (i:Tx N (Fin 3)):Decidable (actualPortAuxPastIdx432 i):=by
  unfold actualPortAuxPastIdx432
  infer_instance
variable [LinearOrder (ActualPortAuxPast432 N⊕ActualPortAuxOther432 N)]

theorem actualPortListSubtypeLift432 {ι:Type*}(p:ι→Prop)(l:List ι)(h:∀x∈l,p x):
    ∃r:List {x:ι//p x},r.map Subtype.val=l:=by
  induction l with
  | nil=>exact ⟨[],rfl⟩
  | cons x l ih=>
    obtain ⟨r,hr⟩:=ih (fun y hy=>h y (by simp [hy]))
    exact ⟨⟨x,h x (by simp)⟩::r,by simp [hr]⟩

theorem actualPortAuxPastWordEmbed432(p:List (ActualPortAuxPast432 N)):
    actualPortExteriorReindex432 (actualPortAuxPastSplit432 N).symm
      (actualPortAuxFirstAlgMixed432 (actualPortGrassWord432 p))=
      actualPortGrassWord432 (p.map Subtype.val):=by
  induction p with
  | nil=>simp [actualPortGrassWord432]
  | cons i p ih=>
    simp only [actualPortGrassWord432,List.map_cons,List.prod_cons,map_mul]
    change actualPortExteriorReindex432 (actualPortAuxPastSplit432 N).symm
      (actualPortAuxFirstAlgMixed432 (actualPortGrassGen432 i))*
      actualPortExteriorReindex432 (actualPortAuxPastSplit432 N).symm
        (actualPortAuxFirstAlgMixed432 (actualPortGrassWord432 p))=_
    rw [←actualPortAuxPastGeneratorSplit432 i,actualPortExteriorReindexInverse432,ih]
    rfl

theorem actualPortAuxOtherWordEmbed432(p:List (ActualPortAuxOther432 N)):
    actualPortExteriorReindex432 (actualPortAuxPastSplit432 N).symm
      (actualPortAuxSecondAlgMixed432 (actualPortGrassWord432 p))=
      actualPortGrassWord432 (p.map Subtype.val):=by
  induction p with
  | nil=>simp [actualPortGrassWord432]
  | cons i p ih=>
    simp only [actualPortGrassWord432,List.map_cons,List.prod_cons,map_mul]
    change actualPortExteriorReindex432 (actualPortAuxPastSplit432 N).symm
      (actualPortAuxSecondAlgMixed432 (actualPortGrassGen432 i))*
      actualPortExteriorReindex432 (actualPortAuxPastSplit432 N).symm
        (actualPortAuxSecondAlgMixed432 (actualPortGrassWord432 p))=_
    rw [←actualPortAuxOtherGeneratorSplit432 i,actualPortExteriorReindexInverse432,ih]
    rfl

theorem actualPortAuxPastOtherRefNonzero432:
    actualPortBerezinLight432 (actualPortGrassGaussian432 (actualPortAuxPastCharge432 N))≠0∧
    actualPortBerezinLight432 (actualPortGrassGaussian432 (actualPortAuxOtherCharge432 N))≠0:=by
  have h:=actualPortAuxPastReferenceNormalized432 (1:actualPortGrass432 (ActualPortAuxPast432 N))
    (1:actualPortGrass432 (ActualPortAuxOther432 N))
  simp only [map_one,one_mul,mul_one,div_self (actualPortAuxNegativePhysicalReference432 (N:=N))] at h
  constructor <;> intro hz <;> simp [hz] at h

theorem actualPortAuxPastOtherWordRead432(l r:List (Tx N (Fin 3)))
    (hl:∀i∈l,actualPortAuxPastIdx432 i)(hr:∀i∈r,¬actualPortAuxPastIdx432 i):
    actualPortCenteredAuxRead432 (-actualPortAuxPhysicalCharge432 N) (l++r)=
      actualPortCenteredAuxRead432 (-actualPortAuxPhysicalCharge432 N) l*
      actualPortCenteredAuxRead432 (-actualPortAuxPhysicalCharge432 N) r:=by
  obtain ⟨p,rfl⟩:=actualPortListSubtypeLift432 actualPortAuxPastIdx432 l hl
  obtain ⟨q,rfl⟩:=actualPortListSubtypeLift432 (fun i=>¬actualPortAuxPastIdx432 i) r hr
  obtain ⟨hp,hq⟩:=actualPortAuxPastOtherRefNonzero432 (N:=N)
  have h:=actualPortAuxPastReferenceNormalized432 (actualPortGrassWord432 p) (actualPortGrassWord432 q)
  rw [map_mul (actualPortExteriorReindex432 (actualPortAuxPastSplit432 N).symm),actualPortAuxPastWordEmbed432,actualPortAuxOtherWordEmbed432] at h
  have h₁:=actualPortAuxPastReferenceNormalized432 (actualPortGrassWord432 p) (1:actualPortGrass432 (ActualPortAuxOther432 N))
  rw [map_one (actualPortAuxSecondAlgMixed432),mul_one,actualPortAuxPastWordEmbed432,mul_one,div_self hq,mul_one] at h₁
  have h₂:=actualPortAuxPastReferenceNormalized432 (1:actualPortGrass432 (ActualPortAuxPast432 N)) (actualPortGrassWord432 q)
  rw [map_one (actualPortAuxFirstAlgMixed432),one_mul,actualPortAuxOtherWordEmbed432,mul_one,div_self hp,one_mul] at h₂
  unfold actualPortCenteredAuxRead432
  rw [show actualPortGrassWord432 (p.map Subtype.val++q.map Subtype.val)=
    actualPortGrassWord432 (p.map Subtype.val)*actualPortGrassWord432 (q.map Subtype.val) by
      simp [actualPortGrassWord432,List.map_append,List.prod_append],h,h₁,h₂]

theorem actualPortGrassTwoWordSwap432{m:Type*}[Fintype m][LinearOrder m](l r:List m):
    actualPortGrassWord432 l*actualPortGrassWord432 r=
      (-1:ℂ)^(l.length*r.length) • (actualPortGrassWord432 r*actualPortGrassWord432 l):=by
  induction r with
  | nil=>simp [actualPortGrassWord432]
  | cons i r ih=>
    change actualPortGrassWord432 l*(actualPortGrassGen432 i*actualPortGrassWord432 r)=
      (-1:ℂ)^(l.length*(r.length+1)) • ((actualPortGrassGen432 i*actualPortGrassWord432 r)*actualPortGrassWord432 l)
    have hs:actualPortGrassWord432 l*actualPortGrassGen432 i=
        (-1:ℂ)^l.length • (actualPortGrassGen432 i*actualPortGrassWord432 l):=
      actualPortAuxWordSwap432 i l
    rw [←mul_assoc,hs,smul_mul_assoc,mul_assoc,ih,mul_smul_comm,smul_smul,Nat.mul_add,Nat.mul_one,pow_add,
      ←mul_assoc (actualPortGrassGen432 i),mul_comm ((-1:ℂ)^l.length)]

theorem actualPortAuxOtherPastWordRead432(l r:List (Tx N (Fin 3)))
    (hl:∀i∈l,¬actualPortAuxPastIdx432 i)(hr:∀i∈r,actualPortAuxPastIdx432 i):
    actualPortCenteredAuxRead432 (-actualPortAuxPhysicalCharge432 N) (l++r)=
      actualPortCenteredAuxRead432 (-actualPortAuxPhysicalCharge432 N) l*
      actualPortCenteredAuxRead432 (-actualPortAuxPhysicalCharge432 N) r:=by
  let B:Op (Tx N (Fin 3)):=-actualPortAuxPhysicalCharge432 N
  have he:actualPortCenteredAuxRead432 B (l++r)=
      (-1:ℂ)^(l.length*r.length)*actualPortCenteredAuxRead432 B (r++l):=by
    unfold actualPortCenteredAuxRead432
    rw [show actualPortGrassWord432 (l++r)=actualPortGrassWord432 l*actualPortGrassWord432 r by
      simp [actualPortGrassWord432,List.map_append,List.prod_append],actualPortGrassTwoWordSwap432,
      ←show actualPortGrassWord432 (r++l)=actualPortGrassWord432 r*actualPortGrassWord432 l by
        simp [actualPortGrassWord432,List.map_append,List.prod_append],mul_smul_comm,map_smul,smul_eq_mul,mul_div_assoc]
  rw [he,actualPortAuxPastOtherWordRead432 r l hr hl]
  by_cases h:actualPortCenteredAuxRead432 B l=0
  · dsimp [B] at h
    simp [h]
  · have hE:=actualPortCenteredAuxReadEven432 B (actualPortPhysicalCardEven432 N) l h
    rw [(hE.mul_right r.length).neg_one_pow,one_mul,mul_comm]

theorem actualPortCenteredActualHalfContact432(a b:ℂ)(positive negative:List (Tx N (Fin 3)))
    (hp:∀i∈positive,¬actualPortAuxPastIdx432 i)(hn:∀i∈negative,actualPortAuxPastIdx432 i):
    actualPortCenteredContactMap432 (-actualPortAuxPhysicalCharge432 N) a b (positive++negative)=
      actualPortCenteredContactMap432 (-actualPortAuxPhysicalCharge432 N) a b positive*
      actualPortCenteredContactMap432 (-actualPortAuxPhysicalCharge432 N) a b negative:=by
  apply actualPortCenteredContactAppendHalfFactor432 _ (actualPortPhysicalCardEven432 N)
  intro t ht s hs
  apply actualPortAuxOtherPastWordRead432 t.r s.r
  · intro i hi
    exact hp i ((actualPortCenteredSplitSupport432 a b positive t ht).2 i hi)
  · intro i hi
    exact hn i ((actualPortCenteredSplitSupport432 a b negative s hs).2 i hi)

end
end Paper
#print axioms Paper.actualPortAuxPastOtherRefNonzero432
#print axioms Paper.actualPortAuxPastOtherWordRead432
#print axioms Paper.actualPortAuxOtherPastWordRead432
#print axioms Paper.actualPortCenteredActualHalfContact432
