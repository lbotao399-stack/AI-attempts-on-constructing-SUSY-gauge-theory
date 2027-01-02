import ActualOldNativeBareCappedBlockQuarter432
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
noncomputable section
variable {n:ℕ}[NeZero n]
def actualOldNativeBareCappedDerivative432(cut:NativeSite n)(V:ℝ→Config n)(k d:ℕ)(t:ℝ):Op n:=
  fun i j=>iteratedDeriv d (fun t=>actualOldNativeBareCutCappedPower432 cut (V t) k i j) t
theorem actualOldNativeBareCappedDerivativeOutside432(cut:NativeSite n)(V:ℝ→Config n)(k d:ℕ)(t:ℝ)
    (x y:Site n)(h:2*k<actualOldNativeBareBlockDist432 x y)(u v:Fin 4×Fin 3):
    actualOldNativeBareCappedDerivative432 cut V k d t (x,u.1,u.2) (y,v.1,v.2)=0:=by
  unfold actualOldNativeBareCappedDerivative432
  rw [show (fun t=>actualOldNativeBareCutCappedPower432 cut (V t) k (x,u.1,u.2) (y,v.1,v.2))=
    (fun _:ℝ=>(0:ℂ)) from funext (fun t=>actualOldNativeBareCappedPowerOutside432 cut (V t) k x y h u v)]
  cases d <;> simp [iteratedDeriv_const]
theorem actualOldNativeBareCappedDerivativeRow432(cut:NativeSite n)(V:ℝ→Config n)(k d:ℕ)(t:ℝ)
    (B:ℝ)(hB:0≤B)(hEntry:∀i j,‖actualOldNativeBareCappedDerivative432 cut V k d t i j‖≤B)
    (x:Site n)(u:Fin 4×Fin 3):
    ∑j:Slot n,‖actualOldNativeBareCappedDerivative432 cut V k d t (x,u.1,u.2) j‖≤
      12*(4*(k:ℝ)+1)^4*B:=by
  classical
  let D:=actualOldNativeBareCappedDerivative432 cut V k d t
  let s:=Finset.univ.filter (fun y:Site n=>actualOldNativeBareBlockDist432 x y≤2*k)
  have hcard:(s.card:ℝ)≤(4*(k:ℝ)+1)^4:=by
    have h:=actualOldNativeBarePhysicalBallCard432 x (2*k)
    have he:(s.card:ℝ)≤((2*(2*k)+1:ℕ):ℝ)^4:=by exact_mod_cast h
    push_cast at he
    convert he using 1 <;> ring
  change (∑j:Site n×(Fin 4×Fin 3),‖D (x,u.1,u.2) j‖)≤_
  rw [Fintype.sum_prod_type]
  calc
    _≤∑y:Site n,∑v:Fin 4×Fin 3,if y∈s then B else 0:=by
      apply Finset.sum_le_sum;intro y _
      apply Finset.sum_le_sum;intro v _
      by_cases hy:y∈s
      · rw [if_pos hy];exact hEntry _ _
      · rw [if_neg hy]
        have hh:2*k<actualOldNativeBareBlockDist432 x y:=by
          apply lt_of_not_ge;intro h
          exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        rw [show D (x,u.1,u.2) (y,v.1,v.2)=0 from actualOldNativeBareCappedDerivativeOutside432 cut V k d t x y hh u v,
          norm_zero]
    _=(s.card:ℝ)*(12*B):=by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
      simp only [show (4*3:ℕ)=12 by decide,Nat.cast_ofNat]
      simp_rw [mul_ite,mul_zero]
      rw [←Finset.sum_filter]
      simp [s,nsmul_eq_mul]
    _≤_:=by
      refine (mul_le_mul_of_nonneg_right hcard (by positivity : 0≤12*B)).trans_eq ?_
      ring
theorem actualOldNativeBareCappedDerivativeCol432(cut:NativeSite n)(V:ℝ→Config n)(k d:ℕ)(t:ℝ)
    (B:ℝ)(hB:0≤B)(hEntry:∀i j,‖actualOldNativeBareCappedDerivative432 cut V k d t i j‖≤B)
    (y:Site n)(v:Fin 4×Fin 3):
    ∑i:Slot n,‖actualOldNativeBareCappedDerivative432 cut V k d t i (y,v.1,v.2)‖≤
      12*(4*(k:ℝ)+1)^4*B:=by
  classical
  let D:=actualOldNativeBareCappedDerivative432 cut V k d t
  let s:=Finset.univ.filter (fun x:Site n=>actualOldNativeBareBlockDist432 x y≤2*k)
  have hcard:(s.card:ℝ)≤(4*(k:ℝ)+1)^4:=by
    have h:=actualOldNativeBarePhysicalBallColCard432 y (2*k)
    have he:(s.card:ℝ)≤((2*(2*k)+1:ℕ):ℝ)^4:=by exact_mod_cast h
    push_cast at he
    convert he using 1 <;> ring
  change (∑i:Site n×(Fin 4×Fin 3),‖D i (y,v.1,v.2)‖)≤_
  rw [Fintype.sum_prod_type]
  calc
    _≤∑x:Site n,∑u:Fin 4×Fin 3,if x∈s then B else 0:=by
      apply Finset.sum_le_sum;intro x _
      apply Finset.sum_le_sum;intro u _
      by_cases hx:x∈s
      · rw [if_pos hx];exact hEntry _ _
      · rw [if_neg hx]
        have hh:2*k<actualOldNativeBareBlockDist432 x y:=by
          apply lt_of_not_ge;intro h
          exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        rw [show D (x,u.1,u.2) (y,v.1,v.2)=0 from actualOldNativeBareCappedDerivativeOutside432 cut V k d t x y hh u v,
          norm_zero]
    _=(s.card:ℝ)*(12*B):=by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
      simp only [show (4*3:ℕ)=12 by decide,Nat.cast_ofNat]
      simp_rw [mul_ite,mul_zero]
      rw [←Finset.sum_filter]
      simp [s,nsmul_eq_mul]
    _≤_:=by
      refine (mul_le_mul_of_nonneg_right hcard (by positivity : 0≤12*B)).trans_eq ?_
      ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCappedDerivativeOutside432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCappedDerivativeRow432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCappedDerivativeCol432
