import ActualOrdinaryBareQuotientHighEnergy432
import ActualHistoryAliasWeightMass432

/-! Actual fixed before-L one-step straight filter ℓ² mass and
high longitudinally removed denominator. No volume alias count:
the current complete centered box gives an actual p-series sum. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualOrdinaryQuotientFilterConst432 (J:ℕ):ℝ:=
  (Real.exp 0*actualHistAliasLineConstant432 0)^(4*J)*actualHistAliasLineConstant432 0

theorem actualOrdinaryQuotientFilterConstNonnegative432 (J:ℕ):
    0≤actualOrdinaryQuotientFilterConst432 J:=by
  unfold actualOrdinaryQuotientFilterConst432 actualHistAliasLineConstant432
  positivity

theorem actualOrdinaryQuotientFilterBound432 (step:ActualOrdinaryHistoryStep)
    (hOdd:step.L%2=1)(p:HistMomentum)(l:HistAlias step.L)(i:Fin 4)
    (hr:∀j,(p j).im=0)(hx:∀j,|(p j).re|≤3*Real.pi/2):
    ‖histFilter step.L step.J (histAliasMomentum step.L p l) i‖≤
      (step.L:ℝ)*actualOrdinaryQuotientFilterConst432 step.J*actualHistAliasWeight432 step.L step.J l:=by
  have hB:=actualHistCommonBoxAliasDecay432 step.L step.J hOdd p l 0 (by norm_num) hx
    (by intro j; simp [hr j])
  have hL:=actualHistAliasLineDecay432 step.L hOdd p l i 0 (by norm_num) (hx i)
    (by simp [hr i])
  have hLc:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hC:0≤actualHistAliasLineConstant432 0:=by unfold actualHistAliasLineConstant432; positivity
  have hLine:‖histLine step.L (histAliasMomentum step.L p l) i‖≤
      (step.L:ℝ)*actualHistAliasLineConstant432 0:=by
    have hsmall:actualHistAliasLineConstant432 0/(1+|actualHistAliasRealOffset432 step.L l i|)≤
        actualHistAliasLineConstant432 0:=
      div_le_self hC (by linarith [abs_nonneg (actualHistAliasRealOffset432 step.L l i)])
    nlinarith [(div_le_iff₀ hLc).mp (hL.trans hsmall)]
  unfold histFilter
  rw [norm_mul]
  calc
    _≤((Real.exp 0*actualHistAliasLineConstant432 0)^(4*step.J)*
        actualHistAliasWeight432 step.L step.J l)*
        ((step.L:ℝ)*actualHistAliasLineConstant432 0):=
      mul_le_mul hB hLine (norm_nonneg _) (by unfold actualHistAliasWeight432; positivity)
    _=_:=by unfold actualOrdinaryQuotientFilterConst432; ring

def actualOrdinaryQuotientFilterMassConst432 (J:ℕ):ℝ:=
  288*(actualOrdinaryQuotientFilterConst432 J)^2*(∑' z:ℤ,actualHistIntegerWeight432 z)^4

theorem actualOrdinaryQuotientHighFilterMass432 (step:ActualOrdinaryHistoryStep)
    (hOdd:step.L%2=1)(hJ:1≤step.J)(p:HistMomentum)(i:Fin 4)
    (hr:∀j,(p j).im=0)(hx:∀j,|(p j).re|≤3*Real.pi/2):
    (∑l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      ‖histFilter step.L step.J (histAliasMomentum step.L p l) i‖^2/
        (histDelta (histAliasMomentum step.L p l)).re)≤
      (step.L:ℝ)^4*actualOrdinaryQuotientFilterMassConst432 step.J:=by
  classical
  let C:=actualOrdinaryQuotientFilterConst432 step.J
  let w:=actualHistAliasWeight432 step.L step.J
  let B:=Finset.univ.erase (histPrincipalAlias step.L step.hL)
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hC:0≤C:=actualOrdinaryQuotientFilterConstNonnegative432 step.J
  have hw:∀l,0≤w l:=by intro l; unfold w actualHistAliasWeight432; positivity
  have hterm:∀l∈B,
      ‖histFilter step.L step.J (histAliasMomentum step.L p l) i‖^2/
        (histDelta (histAliasMomentum step.L p l)).re≤
      288*(step.L:ℝ)^4*C^2*(w l)^2:=by
    intro l hl
    have hl':l≠histPrincipalAlias step.L step.hL:=(Finset.mem_erase.mp hl).1
    have hd:=actualOrdinaryQuotientHighDeltaLower432 step hOdd p hr hx l hl'
    have hdp:0<(histDelta (histAliasMomentum step.L p l)).re:=
      (show 0<1/(288*(step.L:ℝ)^2) by positivity).trans_le hd
    have hF:=actualOrdinaryQuotientFilterBound432 step hOdd p l i hr hx
    have hFs:‖histFilter step.L step.J (histAliasMomentum step.L p l) i‖^2≤
        ((step.L:ℝ)*C*w l)^2:=pow_le_pow_left₀ (norm_nonneg _) hF 2
    calc
      _≤((step.L:ℝ)*C*w l)^2/(1/(288*(step.L:ℝ)^2)):=
        div_le_div_of_nonneg_of_le hFs (by positivity) (by positivity) hd
      _=_:=by field_simp [hL.ne']; ring
  calc
    _≤∑l∈B,288*(step.L:ℝ)^4*C^2*(w l)^2:=Finset.sum_le_sum hterm
    _=288*(step.L:ℝ)^4*C^2*(∑l∈B,(w l)^2):=by rw [Finset.mul_sum]
    _≤288*(step.L:ℝ)^4*C^2*(∑l:HistAlias step.L,(w l)^2):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _=>sq_nonneg _)
    _≤288*(step.L:ℝ)^4*C^2*(∑' z:ℤ,actualHistIntegerWeight432 z)^4:=
      mul_le_mul_of_nonneg_left (actualHistAliasWeightMass432 step.L step.J hJ) (by positivity)
    _=_:=by unfold actualOrdinaryQuotientFilterMassConst432 C; ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryQuotientHighFilterMass432
