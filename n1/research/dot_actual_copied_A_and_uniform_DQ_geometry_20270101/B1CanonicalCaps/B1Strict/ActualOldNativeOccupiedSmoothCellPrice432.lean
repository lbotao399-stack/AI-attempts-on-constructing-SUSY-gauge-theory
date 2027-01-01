import ActualOldNativeOccupiedSmoothCell432
import ActualOldNativeMfCellFourierDecay432

/-! The actual original smooth cell column has finite analytic
phase bound and exact live-draw multiplicity L^12, yielding
entry L^(-5/2) without an alias-count loss. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open Matrix
open scoped Matrix BigOperators

theorem actualOldSmoothCenteredCap432(L:ℕ)(hL:0<L)(r:HistAlias L)(i:Fin 4):
    |(actualCellCentered L r i:ℝ)|≤(L:ℝ)/2:=by
  have ht:(r i).val<L:=(r i).isLt
  have hu:2*actualCellCentered L r i≤(L:ℤ):=by
    unfold actualCellCentered;omega
  have hl:-(L:ℤ)≤2*actualCellCentered L r i:=by
    unfold actualCellCentered;omega
  rw [abs_le]
  constructor
  · have hh:-(L:ℝ)≤2*(actualCellCentered L r i:ℝ):=by exact_mod_cast hl
    linarith
  · have hh:2*(actualCellCentered L r i:ℝ)≤(L:ℝ):=by exact_mod_cast hu
    linarith

theorem actualOldSmoothOffsetCenteredSum432(L:ℕ)(d:ActualSmoothOffsetChoice L)(i:Fin 4):
    actualSmoothTotalOffset L d i=∑a:Fin 4,actualCellCentered L (d a) i:=by
  simp [actualSmoothTotalOffset,actualCellCentered,Finset.sum_sub_distrib]

theorem actualOldSmoothLiveQuotientCap432(L:ℕ)(hL:0<L)(r:HistAlias L)
    (d:ActualSmoothOffsetChoice L)(h:∀i:Fin 4,(L:ℤ)∣actualCellCentered L r i+actualSmoothTotalOffset L d i)(i:Fin 4):
    |(((actualCellCentered L r i+actualSmoothTotalOffset L d i)/(L:ℤ):ℤ):ℝ)|≤5/2:=by
  have hLp:0<(L:ℝ):=by exact_mod_cast hL
  have h1:|(actualSmoothTotalOffset L d i:ℝ)|≤2*(L:ℝ):=by
    rw [actualOldSmoothOffsetCenteredSum432,Int.cast_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _=>
        actualOldSmoothCenteredCap432 L hL (d a) i).trans_eq (by simp;ring))
  have h2:|((actualCellCentered L r i+actualSmoothTotalOffset L d i):ℝ)|≤(5/2)*(L:ℝ):=by
    exact (abs_add_le _ _).trans ((add_le_add (actualOldSmoothCenteredCap432 L hL r i) h1).trans_eq (by ring))
  have hEq:((actualCellCentered L r i+actualSmoothTotalOffset L d i):ℝ)=
      (L:ℝ)*(((actualCellCentered L r i+actualSmoothTotalOffset L d i)/(L:ℤ):ℤ):ℝ):=by
    exact_mod_cast (Int.mul_ediv_cancel_of_dvd (h i)).symm
  rw [hEq,abs_mul,abs_of_pos hLp] at h2
  nlinarith

theorem actualOldSmoothLivePhaseCap432(L:ℕ)(hL:0<L)(r:HistAlias L)
    (d:ActualSmoothOffsetChoice L)(h:∀i:Fin 4,(L:ℤ)∣actualCellCentered L r i+actualSmoothTotalOffset L d i)
    (w:ℝ)(hw:0≤w)(p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w):
    ‖Complex.exp (Complex.I*∑i,p i*
      (((actualCellCentered L r i+actualSmoothTotalOffset L d i)/(L:ℤ):ℤ):ℂ))‖≤Real.exp (10*w):=by
  let q:=fun i=>((actualCellCentered L r i+actualSmoothTotalOffset L d i)/(L:ℤ):ℤ)
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have he:(Complex.I*∑i,p i*(q i:ℂ)).re=∑i:Fin 4,-(p i).im*(q i:ℝ):=by
    simp [Complex.mul_re,Complex.mul_im,Finset.sum_neg_distrib]
  change (Complex.I*∑i,p i*(q i:ℂ)).re≤_
  rw [he]
  calc
    _≤∑i:Fin 4,w*(5/2):=by
      apply Finset.sum_le_sum
      intro i _
      calc
        _≤|-(p i).im*(q i:ℝ)|:=le_abs_self _
        _=|(p i).im| *|(q i:ℝ)|:=by rw [abs_mul,abs_neg]
        _≤_:=mul_le_mul (hp i).2.le (actualOldSmoothLiveQuotientCap432 L hL r d h i)
          (abs_nonneg _) hw
    _=_:=by simp;ring

theorem actualOldSmoothLiveFinsetCount432(L:ℕ)(hL:0<L)(r:HistAlias L):
    ((Finset.univ:Finset (ActualSmoothOffsetChoice L)).filter
      (fun d=>∀i:Fin 4,(L:ℤ)∣actualCellCentered L r i+actualSmoothTotalOffset L d i)).card=L^12:=by
  have h:=actualSmoothLiveCardExact432 L hL r
  unfold actualSmoothLive432 at h
  rw [Fintype.card_subtype] at h
  exact h

theorem actualOldNativeOccupiedSmoothCellPrice432(L:ℕ)(hL:0<L)(w:ℝ)(hw:0≤w)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)(a:ActualCellSpin L)(b:Fin 4):
    ‖actualCellSmoothColumn L p a b‖≤
      Real.exp (10*w)*Real.sqrt L/(L:ℝ)^3:=by
  classical
  have hLp:0<(L:ℝ):=by exact_mod_cast hL
  unfold actualCellSmoothColumn
  split
  · let P:=fun d:ActualSmoothOffsetChoice L=>∀i:Fin 4,(L:ℤ)∣actualCellCentered L a.1 i+actualSmoothTotalOffset L d i
    let Z:=fun d:ActualSmoothOffsetChoice L=>Complex.exp (Complex.I*∑i,p i*
      (((actualCellCentered L a.1 i+actualSmoothTotalOffset L d i)/(L:ℤ):ℤ):ℂ))
    have hs:‖∑d:ActualSmoothOffsetChoice L,if P d then Z d else 0‖≤
      (L:ℝ)^12*Real.exp (10*w):=by
      calc
        _≤∑d:ActualSmoothOffsetChoice L,‖if P d then Z d else 0‖:=norm_sum_le _ _
        _≤∑d:ActualSmoothOffsetChoice L,if P d then Real.exp (10*w) else 0:=by
          apply Finset.sum_le_sum
          intro d _
          by_cases hd:P d
          · simp only [hd,if_true]; exact actualOldSmoothLivePhaseCap432 L hL a.1 d hd w hw p hp
          · simp [hd]
        _=_:=by
          rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
          rw [show (Finset.univ.filter P).card=L^12 from actualOldSmoothLiveFinsetCount432 L hL a.1]
          push_cast;rfl
    change ‖(((L:ℝ)*Real.sqrt L:ℝ):ℂ)/(L:ℂ)^16*
      ∑d:ActualSmoothOffsetChoice L,if P d then Z d else 0‖≤_
    rw [norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
    field_simp [hLp.ne']
  · simp
    positivity

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOccupiedSmoothCellPrice432
