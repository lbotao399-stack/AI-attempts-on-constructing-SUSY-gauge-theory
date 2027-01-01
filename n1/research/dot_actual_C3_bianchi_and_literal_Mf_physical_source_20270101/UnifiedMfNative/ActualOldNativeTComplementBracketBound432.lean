import ActualOldNativeMfAliasProductBound432

/-! Literal outgoing complement bracket in the corrected
nonprincipal T. Exact fixed six/two-face and four-axis
sums; no coefficient count growing with the block width. -/
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section

theorem actualOldNativeTComplementBracketBound432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(Sp Hs H D G:ℝ)(hSp:0≤Sp)(hHs:0≤Hs)(hH:0≤H)(hD:0≤D)(hG:0≤G)
    (hs:‖(actualOrdinaryPoleStep S step).s p‖≤Sp)
    (hsc:‖actualRegularHscalar (actualOrdinaryPoleStep S step) p‖≤Hs)
    (hh:∀i j,‖actualRegularHsymbol (actualOrdinaryPoleStep S step) p i j‖≤H)
    (hd:∀i j,‖histD1 p i j‖≤D)(hds:∀i j,‖histD1star p i j‖≤D)
    (hg:∀i j,‖(Matrix.diagonal ((actualOrdinaryPoleStep S step).Ghat p)) i j‖≤G)
    (a b:HistTwo):
    ‖((((actualOrdinaryPoleStep S step).s p^2*
       actualRegularHscalar (actualOrdinaryPoleStep S step) p) • (1:Matrix HistTwo HistTwo ℂ)-
       ((actualOrdinaryPoleStep S step).s p*actualRegularHscalar (actualOrdinaryPoleStep S step) p) •
        (actualRegularHsymbol (actualOrdinaryPoleStep S step) p*histD1 p*
          Matrix.diagonal ((actualOrdinaryPoleStep S step).Ghat p)*histD1star p)) a b)‖≤
      Sp^2*Hs+96*Sp*Hs*H*D^2*G:=by
  let O:=actualOrdinaryPoleStep S step
  let h:=actualRegularHsymbol O p
  let d:=histD1 p
  let g:=Matrix.diagonal (O.Ghat p)
  let ds:=histD1star p
  have hc:Fintype.card HistTwo=6:=by decide
  have h1:∀i j,‖(h*d) i j‖≤6*H*D:=by
    intro i j
    simpa [hc] using actualOldNativeMfMatMulEntryBound432 h d H D hH hD hh hd i j
  have h2:∀i j,‖(h*d*g) i j‖≤4*(6*H*D)*G:=by
    intro i j
    simpa using actualOldNativeMfMatMulEntryBound432 (h*d) g _ G (by positivity) hG h1 hg i j
  have h3:=actualOldNativeMfMatMulEntryBound432 (h*d*g) ds _ D (by positivity) hD h2 hds a b
  rw [Fintype.card_fin] at h3
  have h4:‖(h*d*g*ds) a b‖≤96*H*D^2*G:=h3.trans_eq (by norm_num;ring)
  have he:‖(1:Matrix HistTwo HistTwo ℂ) a b‖≤1:=by rw [Matrix.one_apply]; split <;> norm_num
  rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_pow]
  exact (add_le_add (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hs 2) hsc (norm_nonneg _) (by positivity)) he (norm_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul hs hsc (norm_nonneg _) hSp) h4 (norm_nonneg _) (by positivity))).trans_eq (by ring)

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTComplementBracketBound432
