import ActualOldFineComplementUniformRealCap432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators
theorem actualOldFineComplementFactorEntry432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (D H:ℝ)(hD:0≤D)(hH:0≤H)(hq:histQ p≠0)
    (hF:∀a b,‖actualOrdinaryFineComplement432 S step p l a b‖≤
      D*Real.sqrt (actualHistQNormSq432 p))
    (hM:∀a b,‖actualRegularHsymbol (actualOrdinaryPoleStep S step) p a b‖≤H)
    (a b:HistThree):
    ‖(((actualHistQNormSq432 p:ℂ)⁻¹) •
      (actualOrdinaryFineComplement432 S step p l*
        actualRegularHsymbol (actualOrdinaryPoleStep S step) p*(histDnext 2 p)ᴴ)) a b‖≤144*D*H:=by
  let s:=actualHistQNormSq432 p
  let r:=Real.sqrt s
  let F:=actualOrdinaryFineComplement432 S step p l
  let M:=actualRegularHsymbol (actualOrdinaryPoleStep S step) p
  let E:Matrix HistTwo HistThree ℂ:=(histDnext 2 p)ᴴ
  have hs:0<s:=actualHistQNormSqPositive432 p hq
  have hr:0≤r:=Real.sqrt_nonneg _
  have hrr:r^2=s:=Real.sq_sqrt hs.le
  have hq' (i:Fin 4):‖histQ p i‖≤r:=by
    apply (Real.le_sqrt (norm_nonneg _) hs.le).mpr
    exact Finset.single_le_sum (f:=fun j:Fin 4=>‖histQ p j‖^2)
      (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
  have hE (i:HistTwo)(j:HistThree):‖E i j‖≤4*r:=by
    change ‖star (histDnext 2 p j i)‖≤4*r
    rw [norm_star]
    exact actualOldFineComplementDnextEntry432 2 p r hr hq' j i
  have h1(i:HistThree)(j:HistTwo):‖(F*M) i j‖≤(Fintype.card HistTwo:ℝ)*(D*r)*H:=
    actualOldNativeMfMatMulEntryBound432 F M _ _ (by positivity) hH hF hM i j
  have hb:=actualOldNativeMfMatMulEntryBound432 (F*M) E _ _ (by positivity) (by positivity) h1 hE a b
  have hc:Fintype.card HistTwo=6:=by decide
  rw [hc] at hb
  push_cast at hb
  change ‖(((s:ℂ)⁻¹) • (F*M*E)) a b‖≤_
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  calc
    _≤s⁻¹*(6*(6*(D*r)*H)*(4*r)):=mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hs.le)
    _=144*D*H*(r^2/s):=by ring
    _=_:=by rw [hrr,div_self hs.ne',mul_one]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFineComplementFactorEntry432
