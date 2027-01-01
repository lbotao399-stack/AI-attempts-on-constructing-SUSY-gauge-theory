import ActualOldNativeTFilterAliasBounds432
import ActualOldNativeTNextAliasPolePhysical432

/-! True local one-step numerator A and remainder R used in
the corrected HDelta (not the cumulative history remainder).
Actual alias square sum removes all L⁴ count. -/
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section

def actualOldNativeOneStepFilterConstant432(J:ℕ)(w:ℝ):ℝ:=
  actualOldNativeBoxAliasConstant432 J w*Real.exp w

theorem actualOldNativeOneStepFilterBoth432(step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)
    (p:HistMomentum)(l:HistAlias step.L)(w:ℝ)(hw:0≤w)
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤w)(i:Fin 4):
    ‖histFilter step.L step.J (histAliasMomentum step.L p l) i‖≤
      actualOldNativeOneStepFilterConstant432 step.J w*(step.L:ℝ)*actualHistAliasWeight432 step.L step.J l ∧
    ‖histFilterStar step.L step.J (histAliasMomentum step.L p l) i‖≤
      actualOldNativeOneStepFilterConstant432 step.J w*(step.L:ℝ)*actualHistAliasWeight432 step.L step.J l:=by
  have hneg:=actualOldNativeTF1AliasBound432 step hOdd p l w hw hx hy i i
  have hpos:=actualOldNativeTF1AliasBound432 step hOdd (-p) (actualHistAliasFlip432 step.L l) w hw
    (by simpa using hx) (by simpa using hy) i i
  rw [actualHistAliasFlipMomentum432 step.L hOdd,actualHistAliasFlipWeight432 step.L step.J hOdd,neg_neg] at hpos
  exact ⟨by simpa [histF1Diag,actualOldNativeOneStepFilterConstant432] using hpos,
    by simpa [histF1Diag,histFilterStar,actualOldNativeOneStepFilterConstant432] using hneg⟩

theorem actualOldNativeOneStepRemainderBound432(steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(hJ:1≤step.J)
    (p:HistMomentum)(w G κmin:ℝ)(hw:0≤w)(hw1:w≤1/100)(hG:0≤G)
    (hmin:0<κmin)(hκ:κmin≤step.κ)
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤w)
    (hGhat:∀l:HistAlias step.L,∀i,‖(actualOldDiagonalHistory432 steps).Ghat (histAliasMomentum step.L p l) i‖≤G)
    (i:Fin 4):
    ‖histOneStepRemainder (actualOldDiagonalHistory432 steps) step p i‖≤
      288*(actualOldNativeOneStepFilterConstant432 step.J w)^2*G*
        (∑'z:ℤ,actualHistIntegerWeight432 z)^4+κmin⁻¹:=by
  let S:=actualOldDiagonalHistory432 steps
  let L:ℝ:=step.L
  let F:=actualOldNativeOneStepFilterConstant432 step.J w
  have hL:0<L:=by dsimp [L];exact_mod_cast step.hL
  have hF:0≤F:=by unfold F actualOldNativeOneStepFilterConstant432 actualOldNativeBoxAliasConstant432 actualHistAliasLineConstant432;positivity
  have hGs:∀(l:HistAlias step.L),l≠histPrincipalAlias step.L step.hL→
    ‖S.Gmer (histAliasMomentum step.L p l) i‖≤288*G*L^2:=by
    intro l hl
    let d:=actualOldNativeAliasRadius432 step.L l
    have hd:1≤d:=actualOldNativeAliasRadiusOne432 step.L l
    have hDen:=actualOldNativeNextAliasPoleLower432 steps step hOdd p l hl hx (fun i=>(hy i).trans hw1)
    have hDen':(1/288:ℝ)/L^2≤‖S.s (histAliasMomentum step.L p l)‖:=by
      apply le_trans _ hDen
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    unfold ActualDiagonalPoleSplit.Gmer
    rw [norm_div]
    calc
      _≤G/‖S.s (histAliasMomentum step.L p l)‖:=div_le_div_of_nonneg_right (hGhat l i) (norm_nonneg _)
      _≤G/((1/288:ℝ)/L^2):=div_le_div_of_nonneg_left hG (by positivity) hDen'
      _=_:=by field_simp [hL.ne'] <;> ring
  let K:ℝ:=288*F^2*G*L^4
  have hterm:∀l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      ‖histFilter step.L step.J (histAliasMomentum step.L p l) i*
        histFilterStar step.L step.J (histAliasMomentum step.L p l) i*S.Gmer (histAliasMomentum step.L p l) i‖≤
      K*(actualHistAliasWeight432 step.L step.J l)^2:=by
    intro l hl
    let W:=actualHistAliasWeight432 step.L step.J l
    have hW:0≤W:=actualHistAliasWeightNonnegative432 step.L step.J l
    obtain ⟨hf,hfs⟩:=actualOldNativeOneStepFilterBoth432 step hOdd p l w hw hx hy i
    rw [norm_mul,norm_mul]
    exact (mul_le_mul (mul_le_mul hf hfs (norm_nonneg _) (by positivity))
      (hGs l (Finset.mem_erase.mp hl).1) (norm_nonneg _) (by positivity)).trans_eq (by unfold K L F;ring)
  have hsum:‖∑l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      histFilter step.L step.J (histAliasMomentum step.L p l) i*
        histFilterStar step.L step.J (histAliasMomentum step.L p l) i*S.Gmer (histAliasMomentum step.L p l) i‖≤
      K*(∑'z:ℤ,actualHistIntegerWeight432 z)^4:=by
    calc
      _≤∑l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),‖histFilter step.L step.J (histAliasMomentum step.L p l) i*
          histFilterStar step.L step.J (histAliasMomentum step.L p l) i*S.Gmer (histAliasMomentum step.L p l) i‖:=norm_sum_le _ _
      _≤∑l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),K*(actualHistAliasWeight432 step.L step.J l)^2:=
        Finset.sum_le_sum hterm
      _≤∑l:HistAlias step.L,K*(actualHistAliasWeight432 step.L step.J l)^2:=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _=>by unfold K; positivity)
      _≤_:=by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (actualHistAliasWeightMass432 step.L step.J hJ) (by unfold K;positivity)
  unfold histOneStepRemainder
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_pow,Complex.norm_natCast,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hmin.trans_le hκ)]
  change ‖∑l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      histFilter step.L step.J (histAliasMomentum step.L p l) i*
        histFilterStar step.L step.J (histAliasMomentum step.L p l) i*S.Gmer (histAliasMomentum step.L p l) i‖/L^4+step.κ⁻¹≤_
  have hInv:step.κ⁻¹≤κmin⁻¹:=(inv_le_inv₀ (hmin.trans_le hκ) hmin).mpr hκ
  exact (add_le_add (div_le_div_of_nonneg_right hsum (by positivity)) hInv).trans_eq (by dsimp [K,F,L];field_simp [show (step.L:ℝ)≠0 from hL.ne'] <;> ring)

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeOneStepFilterBoth432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeOneStepRemainderBound432
