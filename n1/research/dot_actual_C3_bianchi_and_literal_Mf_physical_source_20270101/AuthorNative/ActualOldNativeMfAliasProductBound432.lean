import ActualOldRegisterPositiveRowsUnified432
import ActualHistoryAliasWeightMass432

/-! Literal corrected M_f four-matrix product entry bound.
The actual T alias entry bound remains the separate original
before-L analytic estimate; no A0 substitution. The two J
bounds are derived from the actual ell entries and cd constants. -/
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section

theorem actualOldNativeMfMatMulEntryBound432 {I R K:Type}[Fintype R]
    (A:Matrix I R ℂ)(B:Matrix R K ℂ)(a b:ℝ)(ha:0≤a)(hb:0≤b)
    (hA:∀i r,‖A i r‖≤a)(hB:∀r k,‖B r k‖≤b)(i:I)(k:K):
    ‖(A*B) i k‖≤(Fintype.card R:ℝ)*a*b:=by
  rw [Matrix.mul_apply]
  calc
    _≤∑r:R,‖A i r*B r k‖:=norm_sum_le _ _
    _≤∑r:R,a*b:=Finset.sum_le_sum (fun r _=>by
      rw [norm_mul]; exact mul_le_mul (hA i r) (hB r k) (norm_nonneg _) ha)
    _=_:=by simp [nsmul_eq_mul,mul_assoc]

theorem actualOldNativeJEntryBound432(S:ActualDiagonalPoleSplit)(σ cd:ℝ)(B:ActualRootBounds)
    (p:HistMomentum)(C:ℝ)(hC:0≤C)(hcd:Real.sqrt cd≤C)
    (hEll:∀i j,‖actualEllSymbol S σ cd B p i j‖≤C)(a:HistDoubledTwo)(b:HistTwo):
    ‖actualJSymbol S σ cd B p a b‖≤C:=by
  cases a with
  | inl a =>
    by_cases h:a=b
    · simpa [actualJSymbol,h,Complex.norm_real,abs_of_nonneg (Real.sqrt_nonneg cd)] using hcd
    · simpa [actualJSymbol,h] using hC
  | inr a => exact hEll a b

theorem actualOldNativeMfAliasProductBound432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(p:HistMomentum)(l:HistAlias step.L)
    (JF HI TT JO:ℝ)(hJF:0≤JF)(hHI:0≤HI)(hTT:0≤TT)(hJO:0≤JO)
    (hF:∀a b,‖actualJSymbol S row.σfine row.cdfine row.fineRoot
      (histAliasMomentum step.L p l) a b‖≤JF)
    (hI:∀a b,‖actualModifiedHinv S row.σfine (histAliasMomentum step.L p l) a b‖≤HI)
    (hT:∀a b,‖actualRegularTAlias S step p l a b‖≤
      TT/(step.L:ℝ)^2*actualHistAliasWeight432 step.L step.J l)
    (hO:∀a b,‖actualJSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot (-p) a b‖≤JO)
    (a b:HistDoubledTwo):
    ‖actualOrdinaryMf S step row p l a b‖≤
      (216*JF*HI*TT*JO)/(step.L:ℝ)^2*actualHistAliasWeight432 step.L step.J l:=by
  let k:=histAliasMomentum step.L p l
  let Jf:=actualJSymbol S row.σfine row.cdfine row.fineRoot k
  let I:=actualModifiedHinv S row.σfine k
  let T:=actualRegularTAlias S step p l
  let Jo:=actualComplexSymbolDual (actualJSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot) p
  let v:=TT/(step.L:ℝ)^2*actualHistAliasWeight432 step.L step.J l
  have hv:0≤v:=by unfold v actualHistAliasWeight432;positivity
  have ho:∀i j,‖Jo i j‖≤JO:=fun i j=>hO j i
  have h1:∀i j,‖(Jf*I) i j‖≤(Fintype.card HistTwo:ℝ)*JF*HI:=
    fun i j=>actualOldNativeMfMatMulEntryBound432 Jf I JF HI hJF hHI hF hI i j
  have h2:∀i j,‖(Jf*I*T) i j‖≤(Fintype.card HistTwo:ℝ)*((Fintype.card HistTwo:ℝ)*JF*HI)*v:=
    fun i j=>actualOldNativeMfMatMulEntryBound432 (Jf*I) T _ v (by positivity) hv h1 hT i j
  have h3:=actualOldNativeMfMatMulEntryBound432 (Jf*I*T) Jo _ JO (by positivity) hJO h2 ho a b
  have hc:Fintype.card HistTwo=6:=by decide
  rw [hc] at h3
  change ‖(Jf*I*T*Jo) a b‖≤_
  exact h3.trans_eq (by dsimp [v]; push_cast; ring)

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeJEntryBound432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMfAliasProductBound432
