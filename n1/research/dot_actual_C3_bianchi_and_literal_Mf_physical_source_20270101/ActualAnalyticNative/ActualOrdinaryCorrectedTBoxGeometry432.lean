import ActualHistoryUniformPoleAnalytic432
import ActualHistoryCompactBoxCore432
import ActualHistoryExteriorTopDegree432
import ActualHistoryAliasBoxDecay432
import ActualOrdinaryCorrectedTFactorsAnalytic432

/-! Actual odd soft-step principal complex line and box factors
are nonzero on the actual local box, and every literal centered
alias remains in that box. No arbitrary uniform strip at this step. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualHistAliasPhysicalBox432 (L:ℕ)(hL:L%2=1)(w:ℝ)(hw:0<w)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)(l:HistAlias L):
    histAliasMomentum L p l∈actualHistoryComplexBox432 w:=by
  have hLn:0<L:=by omega
  have hLr:0<(L:ℝ):=by exact_mod_cast hLn
  have hL1:(1:ℝ)≤L:=by exact_mod_cast (show 1≤L by omega)
  intro i
  constructor
  · rw [actualHistAliasRe432,abs_div,abs_of_pos hLr]
    apply (div_lt_iff₀ hLr).mpr
    calc
      _≤|(p i).re|+|2*Real.pi*actualHistAliasRealOffset432 L l i|:=abs_add_le _ _
      _<Real.pi+w+2*Real.pi*((L-1:ℝ)/2):=by
        rw [abs_mul,abs_of_nonneg (by positivity:0≤2*Real.pi)]
        exact add_lt_add_of_lt_of_le (hp i).1
          (mul_le_mul_of_nonneg_left (actualHistAliasOffsetBound432 L hL l i) (by positivity))
      _≤_:=by nlinarith
  · rw [actualHistAliasImag432 L hLn p l i,abs_div,abs_of_pos hLr]
    apply (div_lt_iff₀ hLr).mpr
    exact (hp i).2.trans_le (by nlinarith)

theorem actualHistScalePhysicalBox432 (L:ℕ)(hL:L%2=1)(w:ℝ)(hw:0<w)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w):
    histScale L p∈actualHistoryComplexBox432 w:=by
  rw [←histAliasPrincipalMomentum L (by omega) p]
  exact actualHistAliasPhysicalBox432 L hL w hw p hp _

theorem actualHistPhysicalBoxNumerical432 (w:ℝ)(hw:w≤1/100)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w):ActualHistoryNumericalCube432 p:=by
  intro i
  exact ⟨(hp i).1.le.trans (by linarith), (hp i).2.le.trans hw⟩

theorem actualHistPrincipalComplexLineNonzero432 (L:ℕ)(hL:0<L)(p:HistMomentum)
    (hp:∀i,|(p i).re|<2*Real.pi)(i:Fin 4):
    histLine L (histScale L p) i≠0:=by
  intro hz
  have hh:=actualHistLineQChain432 L hL p i
  rw [hz,mul_zero] at hh
  have hp0:p i=0:=(actualHistQComplexCoordinateZero432 (p i) (hp i)).mp (by
    simpa [histQ] using hh.symm)
  have hline:histLine L (histScale L p) i=(L:ℂ):=by
    simp [histLine,histScale,hp0]
  exact (by exact_mod_cast hL.ne' : (L:ℂ)≠0) (hline.symm.trans hz)

theorem actualHistPrincipalComplexBoxNonzero432 (L:ℕ)(hL:0<L)(p:HistMomentum)
    (hp:∀i,|(p i).re|<2*Real.pi):
    histBox L (histScale L p)≠0:=by
  unfold histBox
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  change actualHistBoxCoord432 L (histScale L p i)≠0
  rw [actualHistBoxCoordLine432 L (histScale L p) i]
  exact div_ne_zero
    (mul_ne_zero (Complex.exp_ne_zero _) (actualHistPrincipalComplexLineNonzero432 L hL p hp i))
    (by exact_mod_cast hL.ne')

theorem actualHistPrincipalComplexF2Nonzero432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hp:∀i,|(p i).re|<2*Real.pi)(I:HistFace 2):
    histF2Entry step (histScale step.L p) I≠0:=by
  unfold histF2Entry histLocalBoxPower
  apply mul_ne_zero (pow_ne_zero _ (actualHistPrincipalComplexBoxNonzero432 step.L step.hL p hp))
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact actualHistPrincipalComplexLineNonzero432 step.L step.hL p hp i

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistPrincipalComplexF2Nonzero432
