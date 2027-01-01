import ActualOldNativeLiteralT0Tags432
import Mathlib.Data.Fin.Tuple.Basic

/-! Original smoothing sample average bounded by L^-4 times
the full actual lifted patch L1. Hold the true remaining J-1
ordered draws fixed; the first draw is injective into each
member roster. No uniformity on the distinct output labels. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap
open scoped BigOperators

theorem actualOldNativeDrawL1Cap432 {I:Type}[Fintype I]
    (L J:ℕ)(hL:0<L)
    (m:ActualFirstVariableOffsetChoice L (J+1)→I)
    (lift:I→Fin 4→ℤ)
    (hLift:∀d,lift (m d)=actualFirstVariableOffset L (J+1) d)
    (f:I→ℝ)(hf:∀i,0≤f i):
    ∑d:ActualFirstVariableOffsetChoice L (J+1),actualOldUniformReference432 _ d*f (m d)≤
      ((L:ℝ)^4)⁻¹*∑i:I,f i:=by
  classical
  let B:=Fin 4→Fin L
  let D:=Fin J→B
  let e: B×D≃ActualFirstVariableOffsetChoice L (J+1):=Fin.consEquiv (fun _=>B)
  have hInj(d:D):Function.Injective (fun b:B=>m (e (b,d))):=by
    intro a b hab
    funext k
    have hh:=congrFun (congrArg lift hab) k
    rw [hLift,hLift] at hh
    unfold actualFirstVariableOffset at hh
    dsimp only [e,Fin.consEquiv] at hh
    simp only [Equiv.coe_fn_mk,Prod.fst,Prod.snd] at hh
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at hh
    simp only [Fin.cons_zero,Fin.cons_succ] at hh
    apply Fin.ext
    omega
  have hSum(d:D):∑b:B,f (m (e (b,d)))≤∑i:I,f i:=by
    let g: B↪I:=⟨fun b=>m (e (b,d)),hInj d⟩
    have he:(∑b:B,f (m (e (b,d))))=∑i∈Finset.univ.map g,f i:=by rw [Finset.sum_map];rfl
    rw [he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>hf i)
  have hB:(Fintype.card B:ℝ)=(L:ℝ)^4:=by dsimp [B];simp [Fintype.card_fun]
  have hD:0<(Fintype.card D:ℝ):=by
    letI:Nonempty D:=⟨fun _ _=>⟨0,hL⟩⟩
    exact_mod_cast Fintype.card_pos
  have hc:(Fintype.card (ActualFirstVariableOffsetChoice L (J+1)):ℝ)=
      (Fintype.card B:ℝ)*(Fintype.card D:ℝ):=by
    rw [←Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul]
  unfold actualOldUniformReference432
  rw [←Finset.mul_sum,←e.sum_comp]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  calc
    _≤((Fintype.card (ActualFirstVariableOffsetChoice L (J+1)):ℝ)⁻¹)*
      ∑d:D,∑i:I,f i:=mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun d _=>hSum d)) (by positivity)
    _=_:=by
      rw [hc,hB]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      field_simp [hD.ne',show (L:ℝ)≠0 by exact_mod_cast hL.ne']
      <;> ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDrawL1Cap432
