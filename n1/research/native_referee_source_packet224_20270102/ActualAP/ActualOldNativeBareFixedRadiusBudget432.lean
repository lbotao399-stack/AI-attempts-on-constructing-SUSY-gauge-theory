import ActualNativeCommonFieldJetClosure432
import ActualOldNativeBareCappedBlockQuarter432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {n:ℕ}[NeZero n]{Read:Type}
def actualOldNativeBareFixedRadiusEnvelope432(A:Op n)(r:ℕ)(rm:Link n→List Read)(stride:ℕ)(a p q s:ℝ)
    (hp:0≤p)(hq:0≤q)(hs:0≤s):
    ActualNativeCommonPathJetEnvelope432 (actualOldNativeBarePhysicalBlockBank432 A r rm stride a) where
  e0 i j _ _ _:=if actualOldNativeBareBlockDist432 i.1 j.1≤r then p else 0
  e1 i j _ _ _:=if actualOldNativeBareBlockDist432 i.1 j.1≤r then q else 0
  e2 i j _ _ _:=if actualOldNativeBareBlockDist432 i.1 j.1≤r then s else 0
  pos0 _ _ _ _ _:=by split <;> positivity
  pos1 _ _ _ _ _:=by split <;> positivity
  pos2 _ _ _ _ _:=by split <;> positivity
theorem actualOldNativeBareFixedRadiusRowCol432(r:ℕ)(p:ℝ)(hp:0≤p):
    (∀i:Slot n,(∑j:Slot n,if actualOldNativeBareBlockDist432 i.1 j.1≤r then p else 0)≤
      12*((2*r+1:ℕ):ℝ)^4*p)∧
    (∀j:Slot n,(∑i:Slot n,if actualOldNativeBareBlockDist432 i.1 j.1≤r then p else 0)≤
      12*((2*r+1:ℕ):ℝ)^4*p):=by
  classical
  constructor
  · intro i
    let S:=Finset.univ.filter fun y:Site n=>actualOldNativeBareBlockDist432 i.1 y≤r
    have hc:(S.card:ℝ)≤((2*r+1:ℕ):ℝ)^4:=by exact_mod_cast actualOldNativeBarePhysicalBallCard432 i.1 r
    rw [Fintype.sum_prod_type]
    have he:(∑x:Site n,∑j:Fin 4×Fin 3,if actualOldNativeBareBlockDist432 i.1 x≤r then p else 0)=
        (S.card:ℝ)*(12*p):=by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
      simp only [show (4*3:ℕ)=12 by decide,Nat.cast_ofNat]
      simp_rw [mul_ite,mul_zero]
      rw [←Finset.sum_filter]
      simp [S,nsmul_eq_mul]
    rw [he]
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0≤12*p)).trans_eq (by ring)
  · intro j
    let S:=Finset.univ.filter fun y:Site n=>actualOldNativeBareBlockDist432 y j.1≤r
    have hc:(S.card:ℝ)≤((2*r+1:ℕ):ℝ)^4:=by exact_mod_cast actualOldNativeBarePhysicalBallColCard432 j.1 r
    rw [Fintype.sum_prod_type]
    have he:(∑x:Site n,∑i:Fin 4×Fin 3,if actualOldNativeBareBlockDist432 x j.1≤r then p else 0)=
        (S.card:ℝ)*(12*p):=by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
      simp only [show (4*3:ℕ)=12 by decide,Nat.cast_ofNat]
      simp_rw [mul_ite,mul_zero]
      rw [←Finset.sum_filter]
      simp [S,nsmul_eq_mul]
    rw [he]
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0≤12*p)).trans_eq (by ring)

theorem actualOldNativeBareFixedRadiusBudget432(A:Op n)(r:ℕ)(rm:Link n→List Read)(stride:ℕ)(a p:ℝ)(hp:0≤p):
    let H:=actualOldNativeBarePhysicalBlockBank432 A r rm stride a
    let E:=fun (i j:ActualOldNativeSpinSite432 n)(_ : H.Path i j) (_ _ : Fin 3)=>
      if actualOldNativeBareBlockDist432 i.1 j.1≤r then p else 0
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 H E)
      (ENNReal.ofReal (Real.exp (a*(stride:ℝ)*(32*(2*r+5:ℕ)^4:ℝ))*
        (12*((2*r+1:ℕ):ℝ)^4*p))):=by
  let H:=actualOldNativeBarePhysicalBlockBank432 A r rm stride a
  let P:Op n:=fun i j=>(if actualOldNativeBareBlockDist432 i.1 j.1≤r then p else 0:ℝ)
  have hEq : actualNativePathEnvelopePriceBank432 H
      (fun i j _ _ _=>if actualOldNativeBareBlockDist432 i.1 j.1≤r then p else 0)=
      actualOldNativeBarePhysicalBlockBank432 P r rm stride a:=rfl
  change ActualNativePathBudget432 _ _
  rw [hEq]
  have hp0:=actualOldNativeBareFixedRadiusRowCol432 (n:=n) r p hp
  have hNorm(i j:Slot n):‖P i j‖=if actualOldNativeBareBlockDist432 i.1 j.1≤r then p else 0:=by
    unfold P
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by split <;> positivity)]
  constructor
  · intro i
    rw [actualOldNativeBareBlockRowPriceRead432]
    apply ENNReal.ofReal_le_ofReal
    simp_rw [hNorm]
    have hi:=hp0.1 (i.1.1,i.1.2,i.2)
    exact mul_le_mul_of_nonneg_left hi (Real.exp_nonneg (a*(stride:ℝ)*(32*(2*r+5:ℕ)^4:ℝ)))
  · intro j
    rw [actualOldNativeBareBlockColPriceRead432]
    apply ENNReal.ofReal_le_ofReal
    simp_rw [hNorm]
    have hj:=hp0.2 (j.1.1,j.1.2,j.2)
    exact mul_le_mul_of_nonneg_left hj (Real.exp_nonneg (a*(stride:ℝ)*(32*(2*r+5:ℕ)^4:ℝ)))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareFixedRadiusBudget432
