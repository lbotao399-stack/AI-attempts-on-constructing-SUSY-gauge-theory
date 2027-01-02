import ActualOldNativeBareCutHullLocalRecovered432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]

theorem actualOldNativeBareSiteHSsqEntry432(A:Op n)(x y:Site n)(u v:Fin 4×Fin 3):
    ‖A (x,u.1,u.2) (y,v.1,v.2)‖^2≤actualOldNativeBareSiteBlockHSsq432 A x y:=by
  unfold actualOldNativeBareSiteBlockHSsq432
  calc
    _≤∑j:Fin 4×Fin 3,‖A (x,u.1,u.2) (y,j.1,j.2)‖^2:=
      Finset.single_le_sum (fun j (_:j∈(Finset.univ:Finset (Fin 4×Fin 3)))=>sq_nonneg ‖A (x,u.1,u.2) (y,j.1,j.2)‖) (Finset.mem_univ v)
    _≤_:=Finset.single_le_sum (fun i (_:i∈(Finset.univ:Finset (Fin 4×Fin 3)))=>
      Finset.sum_nonneg (fun (j:Fin 4×Fin 3) _=>sq_nonneg ‖A (x,i.1,i.2) (y,j.1,j.2)‖)) (Finset.mem_univ u)

theorem actualOldNativeBareCappedEntryPrice432(k:ℕ)(A:Op n)(x y:Site n)(u v:Fin 4×Fin 3):
    ‖actualOldNativeBareCappedBlocks432 k A (x,u.1,u.2) (y,v.1,v.2)‖≤
      8*actualOldNativeBareBlockRho432^k:=by
  let b:=actualOldNativeBareBlockRho432^k
  have hb:0<b:=by dsimp [b,actualOldNativeBareBlockRho432];positivity
  have hscale:actualOldNativeBareBlockScale432 k=12*b^2:=by
    unfold actualOldNativeBareBlockScale432
    rw [mul_comm 2 k,pow_mul]
  let z:=actualOldNativeBareSiteBlockHSsq432 A x y/(12*b^2)
  have hcap0:0≤Real.smoothTransition ((4-z)/3):=Real.smoothTransition.nonneg _
  have hcap1:Real.smoothTransition ((4-z)/3)≤1:=Real.smoothTransition.le_one _
  unfold actualOldNativeBareCappedBlocks432 actualOldNativeBareBlockProfile432
  dsimp only
  rw [hscale]
  change ‖(Real.smoothTransition ((4-z)/3):ℂ)*A (x,u.1,u.2) (y,v.1,v.2)‖≤8*b
  by_cases hz:z≥4
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),Complex.ofReal_zero,zero_mul,norm_zero]
    positivity
  · have hsq:actualOldNativeBareSiteBlockHSsq432 A x y < 4*(12*b^2) :=
      (div_lt_iff₀ (by positivity : 0<12*b^2)).mp (lt_of_not_ge hz)
    have he:=actualOldNativeBareSiteHSsqEntry432 A x y u v
    have hab:‖A (x,u.1,u.2) (y,v.1,v.2)‖≤8*b:=by
      by_contra hn
      have hv:8*b<‖A (x,u.1,u.2) (y,v.1,v.2)‖:=lt_of_not_ge hn
      have hs:0<(‖A (x,u.1,u.2) (y,v.1,v.2)‖-8*b)*(‖A (x,u.1,u.2) (y,v.1,v.2)‖+8*b):=
        mul_pos (by linarith) (by positivity)
      nlinarith
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hcap0]
    exact (mul_le_mul_of_nonneg_right hcap1 (norm_nonneg _)).trans (by simpa using hab)

theorem actualOldNativeBareCappedPowerOutside432(cut:NativeSite n)(U:Config n)(k:ℕ)(x y:Site n)
    (h:2*k<actualOldNativeBareBlockDist432 x y)(u v:Fin 4×Fin 3):
    actualOldNativeBareCutCappedPower432 cut U k (x,u.1,u.2) (y,v.1,v.2)=0:=by
  have hz:=((actualOldNativeBareCutSlackRange432 cut).pow k).zero U x y (by omega)
  have he:((actualOldNativeBareCutSlack432 cut U)^k) (x,u.1,u.2) (y,v.1,v.2)=0:=
    congrFun (congrFun hz u) v
  unfold actualOldNativeBareCutCappedPower432 actualOldNativeBareCappedBlocks432
  rw [he,mul_zero]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCappedEntryPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCappedPowerOutside432
