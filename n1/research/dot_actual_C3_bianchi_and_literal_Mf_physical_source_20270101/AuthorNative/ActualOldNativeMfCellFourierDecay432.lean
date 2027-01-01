import ActualHistoryAliasWeightMass432
import ActualOldRegisterPositiveRowsUnified432
import ActualOldScalarCoverRebind432

/-! Literal original MfCell before-L mixed row price: exact actual
centered integer residue, finite alias p-series sum, physical
Fourier coefficient. No added L^4 at the fine-target side. Exact recovered native core;
the actual corrected analytic T/J coefficient cap and periodic
cell seam are the named physical analytic inputs. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
open Set

theorem actualOldNativeHistAliasWeightLinearMass432 (L J:ℕ)(hJ:2≤J):
    (∑l:HistAlias L,actualHistAliasWeight432 L J l)≤
      (∑'z:ℤ,actualHistIntegerWeight432 z)^4:=by
  apply le_trans _ (actualHistAliasWeightMass432 L 1 (by decide))
  apply Finset.sum_le_sum
  intro l _
  unfold actualHistAliasWeight432
  rw [←Finset.prod_pow]
  apply Finset.prod_le_prod
  · intro i _; positivity
  · intro i _
    let x:ℝ:=(1+|actualHistAliasRealOffset432 L l i|)⁻¹
    have hx:0≤x:=by dsimp [x]; positivity
    have hx1:x≤1:=by dsimp [x]; apply (inv_le_one₀ (by positivity)).mpr; linarith [abs_nonneg (actualHistAliasRealOffset432 L l i)]
    change x^J≤(x^1)^2
    rw [pow_one,show J=2+(J-2) by omega,pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hx _) (pow_le_one₀ hx hx1)

theorem actualOldNativeMfCellPhaseCap432 (step:ActualOrdinaryHistoryStep)
    (r:LiftVector)(w:ℝ)(hw:0≤w)(p:HistMomentum)
    (hp:p∈actualHistoryComplexBox432 w)(l:HistAlias step.L)
    (hr:∀i,|(r i:ℝ)|≤(step.L:ℝ)/2):
    ‖Complex.exp (Complex.I*(∑i,histAliasMomentum step.L p l i*(r i:ℂ)))‖≤
      Real.exp (2*w):=by
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hRe: (Complex.I*(∑i,histAliasMomentum step.L p l i*(r i:ℂ))).re=
      ∑i:Fin 4,-(histAliasMomentum step.L p l i).im*(r i:ℝ):=by
    simp [Complex.mul_re,Complex.mul_im,Finset.sum_neg_distrib,Finset.sum_mul]
  rw [hRe]
  calc
    _≤∑i:Fin 4,w/2:=by
      apply Finset.sum_le_sum
      intro i _
      have him:|(histAliasMomentum step.L p l i).im|≤w/(step.L:ℝ):=by
        rw [actualHistAliasImag432 step.L step.hL p l i,abs_div,abs_of_pos hL]
        exact div_le_div_of_nonneg_right (hp i).2.le hL.le
      calc
        _≤|-(histAliasMomentum step.L p l i).im*(r i:ℝ)|:=le_abs_self _
        _=|(histAliasMomentum step.L p l i).im| *|(r i:ℝ)|:=by rw [abs_mul,abs_neg]
        _≤(w/(step.L:ℝ))*((step.L:ℝ)/2):=
          mul_le_mul him (hr i) (abs_nonneg _) (div_nonneg hw hL.le)
        _=_:=by field_simp [hL.ne'] <;> ring
    _=_:=by simp <;> ring

theorem actualOldNativeMfCellCap432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (r:LiftVector)(w C:ℝ)(hw:0≤w)(hC:0≤C)(hJ:2≤step.J)
    (hr:∀i,|(r i:ℝ)|≤(step.L:ℝ)/2)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)
    (hMf:∀l a b,‖actualOrdinaryMf S step row p l a b‖≤
      (C/(step.L:ℝ)^2)*actualHistAliasWeight432 step.L step.J l)
    (a b:HistDoubledTwo):
    ‖actualOrdinaryMfCell S step row r p a b‖≤
      (Real.exp (2*w)*C*(∑' z:ℤ,actualHistIntegerWeight432 z)^4)/(step.L:ℝ)^2:=by
  unfold actualOrdinaryMfCell
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  calc
    _≤∑l:HistAlias step.L,‖Complex.exp (Complex.I*(∑i,histAliasMomentum step.L p l i*(r i:ℂ)))*
      actualOrdinaryMf S step row p l a b‖:=norm_sum_le _ _
    _≤∑l:HistAlias step.L,Real.exp (2*w)*((C/(step.L:ℝ)^2)*
      actualHistAliasWeight432 step.L step.J l):=by
      apply Finset.sum_le_sum
      intro l _
      rw [norm_mul]
      exact mul_le_mul (actualOldNativeMfCellPhaseCap432 step r w hw p hp l hr)
        (hMf l a b) (norm_nonneg _) (Real.exp_pos _).le
    _≤_:=by
      simp_rw [←mul_assoc]
      rw [←Finset.mul_sum]
      have h:=mul_le_mul_of_nonneg_left (actualOldNativeHistAliasWeightLinearMass432 step.L step.J hJ)
        (show 0≤Real.exp (2*w)*(C/(step.L:ℝ)^2) by positivity)
      exact h.trans_eq (by ring)

theorem actualOldNativeMfCellFourierDecay432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (r z:LiftVector)(η w C:ℝ)(hη:0<η)(hw:η<w)(hC:0≤C)(hJ:2≤step.J)
    (hr:∀i,|(r i:ℝ)|≤(step.L:ℝ)/2)
    (a b:HistDoubledTwo)
    (hA:DifferentiableOn ℂ (fun p=>actualOrdinaryMfCell S step row r p a b)
      (actualHistoryComplexBox432 w))
    (hS:ActualPhysicalScalarLocalSeam432 (fun p=>actualOrdinaryMfCell S step row r p a b) w)
    (hMf:∀p∈actualHistoryComplexBox432 w,∀l a b,
      ‖actualOrdinaryMf S step row p l a b‖≤
        (C/(step.L:ℝ)^2)*actualHistAliasWeight432 step.L step.J l):
    |(actualPhysicalScalarComplexCoeff432
      (fun p=>actualOrdinaryMfCell S step row r (fun i=>(p i:ℂ)) a b) z).re|≤
      ((Real.exp (2*w)*C*(∑' q:ℤ,actualHistIntegerWeight432 q)^4)/(step.L:ℝ)^2)*
        Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
  apply actualPhysicalScalarDecayFromBox432 _ η w _ hη hw (by positivity) hA hS
  intro p hp
  exact actualOldNativeMfCellCap432 S step row r w C (hη.le.trans hw.le) hC hJ hr p hp
    (hMf p hp) a b

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeHistAliasWeightLinearMass432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMfCellPhaseCap432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMfCellCap432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMfCellFourierDecay432
