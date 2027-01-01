import ActualOldNativeMfAliasProductBound432

/-! Actual corrected regular T principal and nonprincipal branches.
The estimates expose separately the true one-step HDelta/remainder,
principal reciprocal f2, and the nonprincipal normalized pole.
No width-independent source is inferred merely from analytic safety. -/
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section

theorem actualOldNativeTPrincipalScaledEntry432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(CY F2 HD FI D G H RR:ℝ)
    (hCY:0≤CY)(hF2:0≤F2)(hHD:0≤HD)(hFI:0≤FI)(hD:0≤D)(hG:0≤G)(hH:0≤H)(hRR:0≤RR)
    (hY:‖actualY0Regular S step p‖≤CY)
    (h2:∀i j,‖histF2Diag step (-histScale step.L p) i j‖≤F2*(step.L:ℝ)^2)
    (hδ:∀i j,‖actualHDelta S step p i j‖≤HD)
    (hi:∀i j,‖histF2InvDiag step (histScale step.L p) i j‖≤FI/(step.L:ℝ)^2)
    (hd:∀i j,‖histD1 p i j‖≤D)(hds:∀i j,‖histD1star p i j‖≤D)
    (hg:∀i j,‖(Matrix.diagonal ((actualOrdinaryPoleStep S step).Ghat p)) i j‖≤G)
    (hh:∀i j,‖actualRegularHsymbol S (histScale step.L p) i j‖≤H)
    (hr:∀i j,‖(Matrix.diagonal (histOneStepRemainder S step p)) i j‖≤RR)
    (a b:HistTwo):
    ‖actualTPrincipalSymbol S step p a b‖≤
      (CY*F2+576*FI*D^2*(HD*G+H*RR))/(step.L:ℝ)^2:=by
  let L:ℝ:=step.L
  have hL:0<L:=by dsimp [L]; exact_mod_cast step.hL
  let k:=histScale step.L p
  let O:=actualOrdinaryPoleStep S step
  let X:=actualHDelta S step p
  let I:=histF2InvDiag step k
  let d:=histD1 p
  let ds:=histD1star p
  let g:=Matrix.diagonal (O.Ghat p)
  let h:=actualRegularHsymbol S k
  let r:=Matrix.diagonal (histOneStepRemainder S step p)
  have hc:Fintype.card HistTwo=6:=by decide
  have h1:∀i j,‖(X*I) i j‖≤6*HD*(FI/L^2):=by
    intro i j
    simpa [hc] using actualOldNativeMfMatMulEntryBound432 X I HD (FI/L^2) hHD (by positivity) hδ hi i j
  have h2':∀i j,‖(h*I) i j‖≤6*H*(FI/L^2):=by
    intro i j
    simpa [hc] using actualOldNativeMfMatMulEntryBound432 h I H (FI/L^2) hH (by positivity) hh hi i j
  have h3:∀i j,‖(X*I*d) i j‖≤6*(6*HD*(FI/L^2))*D:=by
    intro i j
    simpa [hc] using actualOldNativeMfMatMulEntryBound432 (X*I) d _ D (by positivity) hD h1 hd i j
  have h4:∀i j,‖(h*I*d) i j‖≤6*(6*H*(FI/L^2))*D:=by
    intro i j
    simpa [hc] using actualOldNativeMfMatMulEntryBound432 (h*I) d _ D (by positivity) hD h2' hd i j
  have h5:∀i j,‖(X*I*d*g) i j‖≤4*(6*(6*HD*(FI/L^2))*D)*G:=by
    intro i j
    simpa using actualOldNativeMfMatMulEntryBound432 (X*I*d) g _ G (by positivity) hG h3 hg i j
  have h6:∀i j,‖(h*I*d*r) i j‖≤4*(6*(6*H*(FI/L^2))*D)*RR:=by
    intro i j
    simpa using actualOldNativeMfMatMulEntryBound432 (h*I*d) r _ RR (by positivity) hRR h4 hr i j
  have hsub:∀i j,‖(X*I*d*g-h*I*d*r) i j‖≤
      4*(6*(6*HD*(FI/L^2))*D)*G+4*(6*(6*H*(FI/L^2))*D)*RR:=by
    intro i j
    exact (norm_sub_le ((X*I*d*g) i j) ((h*I*d*r) i j)).trans (add_le_add (h5 i j) (h6 i j))
  have ht:=actualOldNativeMfMatMulEntryBound432 (X*I*d*g-h*I*d*r) ds _ D (by positivity) hD hsub hds a b
  have ht':‖((X*I*d*g-h*I*d*r)*ds) a b‖≤
      576*FI*D^2*(HD*G+H*RR)/L^2:=by
    rw [Fintype.card_fin] at ht
    exact ht.trans_eq (by norm_num;ring)
  have hs:‖((actualY0Regular S step p/(step.L:ℂ)^4) • histF2Diag step (-k)) a b‖≤CY*F2/L^2:=by
    rw [Matrix.smul_apply,smul_eq_mul,norm_mul,norm_div,norm_pow,Complex.norm_natCast]
    change ‖actualY0Regular S step p‖/L^4*‖histF2Diag step (-k) a b‖≤_
    calc
      _≤CY/L^4*(F2*L^2):=mul_le_mul (div_le_div_of_nonneg_right hY (by positivity)) (h2 a b) (norm_nonneg _) (by positivity)
      _=_:=by field_simp [hL.ne'] <;> ring
  change ‖((actualY0Regular S step p/(step.L:ℂ)^4) • histF2Diag step (-k)) a b+
    ((X*I*d*g-h*I*d*r)*ds) a b‖≤_
  exact (norm_add_le _ _).trans ((add_le_add hs ht').trans_eq (by unfold L; ring))

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTPrincipalScaledEntry432
