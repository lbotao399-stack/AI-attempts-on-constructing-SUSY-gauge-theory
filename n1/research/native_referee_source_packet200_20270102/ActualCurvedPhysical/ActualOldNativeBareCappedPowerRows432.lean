import ActualOldNativeBareCappedEntryPrice432
import ActualOldNativeBarePhysicalBallCard432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]

theorem actualOldNativeBareCappedPowerRow432(cut:NativeSite n)(U:Config n)(k:ℕ)(x:Site n)(u:Fin 4×Fin 3):
    ∑j:Slot n,‖actualOldNativeBareCutCappedPower432 cut U k (x,u.1,u.2) j‖ ≤
      96*(4*(k:ℝ)+1)^4*actualOldNativeBareBlockRho432^k:=by
  classical
  let D:=actualOldNativeBareCutCappedPower432 cut U k
  let b:=8*actualOldNativeBareBlockRho432^k
  let s:=Finset.univ.filter (fun y:Site n=>actualOldNativeBareBlockDist432 x y≤2*k)
  have hb:0≤b:=by dsimp [b,actualOldNativeBareBlockRho432];positivity
  have hcard:(s.card:ℝ)≤(4*(k:ℝ)+1)^4:=by
    have h:=actualOldNativeBarePhysicalBallCard432 x (2*k)
    have he:(s.card:ℝ)≤((2*(2*k)+1:ℕ):ℝ)^4:=by exact_mod_cast h
    push_cast at he
    convert he using 1 <;> ring
  change (∑j:Site n×(Fin 4×Fin 3),‖D (x,u.1,u.2) j‖)≤_
  rw [Fintype.sum_prod_type]
  calc
    _≤∑y:Site n,∑v:Fin 4×Fin 3,if y∈s then b else 0:=by
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum
      intro v _
      by_cases hy:y∈s
      · rw [if_pos hy]
        exact actualOldNativeBareCappedEntryPrice432 k ((actualOldNativeBareCutSlack432 cut U)^k) x y u v
      · rw [if_neg hy]
        have hh:2*k<actualOldNativeBareBlockDist432 x y:=by
          apply lt_of_not_ge
          intro h
          exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        rw [show D (x,u.1,u.2) (y,v.1,v.2)=0 from actualOldNativeBareCappedPowerOutside432 cut U k x y hh u v,norm_zero]
    _=(s.card:ℝ)*(12*b):=by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
      simp only [show (4*3:ℕ)=12 by decide,Nat.cast_ofNat]
      simp_rw [mul_ite,mul_zero]
      rw [←Finset.sum_filter]
      simp [s,nsmul_eq_mul]
    _≤_:=by
      refine (mul_le_mul_of_nonneg_right hcard (by positivity : 0≤12*b)).trans_eq ?_
      dsimp [b]
      ring

theorem actualOldNativeBareCappedPowerCol432(cut:NativeSite n)(U:Config n)(k:ℕ)(y:Site n)(v:Fin 4×Fin 3):
    ∑i:Slot n,‖actualOldNativeBareCutCappedPower432 cut U k i (y,v.1,v.2)‖ ≤
      96*(4*(k:ℝ)+1)^4*actualOldNativeBareBlockRho432^k:=by
  classical
  let D:=actualOldNativeBareCutCappedPower432 cut U k
  let b:=8*actualOldNativeBareBlockRho432^k
  let s:=Finset.univ.filter (fun x:Site n=>actualOldNativeBareBlockDist432 x y≤2*k)
  have hb:0≤b:=by dsimp [b,actualOldNativeBareBlockRho432];positivity
  have hcard:(s.card:ℝ)≤(4*(k:ℝ)+1)^4:=by
    have h:=actualOldNativeBarePhysicalBallColCard432 y (2*k)
    have he:(s.card:ℝ)≤((2*(2*k)+1:ℕ):ℝ)^4:=by exact_mod_cast h
    push_cast at he
    convert he using 1 <;> ring
  change (∑i:Site n×(Fin 4×Fin 3),‖D i (y,v.1,v.2)‖)≤_
  rw [Fintype.sum_prod_type]
  calc
    _≤∑x:Site n,∑u:Fin 4×Fin 3,if x∈s then b else 0:=by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro u _
      by_cases hx:x∈s
      · rw [if_pos hx]
        exact actualOldNativeBareCappedEntryPrice432 k ((actualOldNativeBareCutSlack432 cut U)^k) x y u v
      · rw [if_neg hx]
        have hh:2*k<actualOldNativeBareBlockDist432 x y:=by
          apply lt_of_not_ge
          intro h
          exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        rw [show D (x,u.1,u.2) (y,v.1,v.2)=0 from actualOldNativeBareCappedPowerOutside432 cut U k x y hh u v,norm_zero]
    _=(s.card:ℝ)*(12*b):=by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
      simp only [show (4*3:ℕ)=12 by decide,Nat.cast_ofNat]
      simp_rw [mul_ite,mul_zero]
      rw [←Finset.sum_filter]
      simp [s,nsmul_eq_mul]
    _≤_:=by
      refine (mul_le_mul_of_nonneg_right hcard (by positivity : 0≤12*b)).trans_eq ?_
      dsimp [b]
      ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCappedPowerRow432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCappedPowerCol432
