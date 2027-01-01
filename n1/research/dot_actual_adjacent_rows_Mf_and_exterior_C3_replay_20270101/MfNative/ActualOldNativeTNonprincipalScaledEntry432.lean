import ActualOldNativeMfAliasProductBound432

/-! Actual nonprincipal corrected T before-L price. The
critical D1(k)Gmer(k) product and two L^-4 factors in the
complement coefficient are deliberately exposed separately. -/
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section

theorem actualOldNativeTNonprincipalScaledEntry432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (H DG F1 Ds Cρ F2 Cc:ℝ)
    (hH:0≤H)(hDG:0≤DG)(hF1:0≤F1)(hDs:0≤Ds)(hCρ:0≤Cρ)(hF2:0≤F2)(hCc:0≤Cc)
    (hh:∀i j,‖actualRegularHsymbol S (histAliasMomentum step.L p l) i j‖≤H)
    (hdg:∀i j,‖(histD1 (histAliasMomentum step.L p l)*
      Matrix.diagonal (S.Gmer (histAliasMomentum step.L p l))) i j‖≤DG*(step.L:ℝ))
    (hf1:∀i j,‖histF1Diag step (-(histAliasMomentum step.L p l)) i j‖≤
      F1*(step.L:ℝ)*actualHistAliasWeight432 step.L step.J l)
    (hds:∀i j,‖histD1star p i j‖≤Ds)
    (hρ:‖histLocalBoxPower step (histAliasMomentum step.L p l)*
       histLocalBoxPower step (-(histAliasMomentum step.L p l))/
        ((step.L:ℂ)^8*(S.s (histAliasMomentum step.L p l)^2*
          actualRegularHscalar S (histAliasMomentum step.L p l)))‖≤
       Cρ/(step.L:ℝ)^4*actualHistAliasWeight432 step.L step.J l)
    (hf2:∀i j,‖histF2Diag step (-(histAliasMomentum step.L p l)) i j‖≤F2*(step.L:ℝ)^2)
    (hcc:∀i j,‖(((actualOrdinaryPoleStep S step).s p^2*
       actualRegularHscalar (actualOrdinaryPoleStep S step) p) • (1:Matrix HistTwo HistTwo ℂ)-
       ((actualOrdinaryPoleStep S step).s p*actualRegularHscalar (actualOrdinaryPoleStep S step) p) •
        (actualRegularHsymbol (actualOrdinaryPoleStep S step) p*histD1 p*
          Matrix.diagonal ((actualOrdinaryPoleStep S step).Ghat p)*histD1star p)) i j‖≤Cc)
    (a b:HistTwo):
    ‖actualTNonprincipalSymbol S step p l a b‖≤
      (96*H*DG*F1*Ds+6*Cρ*F2*Cc)/(step.L:ℝ)^2*
      actualHistAliasWeight432 step.L step.J l:=by
  let L:ℝ:=step.L
  have hL:0<L:=by dsimp [L];exact_mod_cast step.hL
  let W:=actualHistAliasWeight432 step.L step.J l
  have hW:0≤W:=by dsimp [W,actualHistAliasWeight432];positivity
  let k:=histAliasMomentum step.L p l
  let O:=actualOrdinaryPoleStep S step
  let h:=actualRegularHsymbol S k
  let d:=histD1 k
  let g:=Matrix.diagonal (S.Gmer k)
  let f1:=histF1Diag step (-k)
  let ds:=histD1star p
  let f2:=histF2Diag step (-k)
  let ρ:=histLocalBoxPower step k*histLocalBoxPower step (-k)/
       ((step.L:ℂ)^8*(S.s k^2*actualRegularHscalar S k))
  let C:Matrix HistTwo HistTwo ℂ:=
       (O.s p^2*actualRegularHscalar O p) • (1:Matrix HistTwo HistTwo ℂ)-
       (O.s p*actualRegularHscalar O p) •
        (actualRegularHsymbol O p*histD1 p*Matrix.diagonal (O.Ghat p)*histD1star p)
  have hc:Fintype.card HistTwo=6:=by decide
  have h1:∀i j,‖(h*(d*g)) i j‖≤6*H*(DG*L):=by
    intro i j
    simpa [hc] using actualOldNativeMfMatMulEntryBound432 h (d*g) H (DG*L) hH (by positivity) hh hdg i j
  have h2:∀i j,‖(h*(d*g)*f1) i j‖≤4*(6*H*(DG*L))*(F1*L*W):=by
    intro i j
    simpa using actualOldNativeMfMatMulEntryBound432 (h*(d*g)) f1 _ (F1*L*W) (by positivity) (by positivity) h1 hf1 i j
  have h3:=actualOldNativeMfMatMulEntryBound432 (h*(d*g)*f1) ds _ Ds (by positivity) hDs h2 hds a b
  have hp:‖(((1/(step.L:ℂ)^4) • (h*d*g*f1*ds)):Matrix HistTwo HistTwo ℂ) a b‖≤96*H*DG*F1*Ds/L^2*W:=by
    rw [Matrix.smul_apply,smul_eq_mul,norm_mul,norm_div,norm_one,norm_pow,Complex.norm_natCast]
    rw [Matrix.mul_assoc h d g]
    change 1/L^4*‖(h*(d*g)*f1*ds) a b‖≤_
    rw [Fintype.card_fin] at h3
    exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by norm_num;field_simp [hL.ne'] <;> ring)
  have h4:=actualOldNativeMfMatMulEntryBound432 f2 C (F2*L^2) Cc (by positivity) hCc hf2 hcc a b
  have hq:‖(ρ • (f2*C)) a b‖≤6*Cρ*F2*Cc/L^2*W:=by
    rw [Matrix.smul_apply,smul_eq_mul,norm_mul]
    rw [hc] at h4
    exact (mul_le_mul hρ h4 (norm_nonneg _) (by positivity)).trans_eq (by dsimp [L,W]; norm_num; field_simp [show (step.L:ℝ)≠0 from hL.ne'] <;> ring)
  change ‖(((1/(step.L:ℂ)^4) • (h*d*g*f1*ds)):Matrix HistTwo HistTwo ℂ) a b+(ρ • (f2*C)) a b‖≤_
  exact (norm_add_le _ _).trans ((add_le_add hp hq).trans_eq (by unfold L W;ring))

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTNonprincipalScaledEntry432
