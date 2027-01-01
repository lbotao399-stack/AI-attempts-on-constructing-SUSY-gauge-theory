import ActualPortEmuWordCoefficientMass432
import ActualPortEmuPhysicalStrengthCoeffBound432
/-! Period-independent l1 coefficient budget for the literal old source
expansion of each physical PRE word. The fixed Z coefficients remain
explicit, and no analytic derivatives or continuum bounds are inferred. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1000000

def actualPortEmuFieldCoeffBudget432:ActualPortFieldLight432→ℝ
  | .strength _ _ _=>648
  | .bilinear upper=>∑ i:SpinIdx×SpinIdx×Fin 3,‖actualPortBilinearSpin432 upper i.1 i.2.1‖*(108*108)

theorem actualPortEmuFieldCoeffBudgetNonneg432(f:ActualPortFieldLight432):0≤actualPortEmuFieldCoeffBudget432 f:=by
  cases f with
  | strength=>norm_num [actualPortEmuFieldCoeffBudget432]
  | bilinear=>unfold actualPortEmuFieldCoeffBudget432; positivity

variable {m B:Side}{α:Type*}
theorem actualPortEmuPhysicalFieldCoeffMassBound432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (z:Cover)(ord:Lattice.Order)(f:ActualPortFieldLight432):
    actualPortEmuWordCoeffMass432 (actualPortPhysicalPreDressedFieldTerms432 X o U t R z ord f)≤actualPortEmuFieldCoeffBudget432 f:=by
  cases f with
  | strength rho sigma b=>
    unfold actualPortPhysicalPreDressedFieldTerms432 actualPortEmuFieldCoeffBudget432
    rw [actualPortEmuWordCoeffMassFinSum432]
    simp_rw [actualPortEmuWordCoeffMassScale432]
    calc
      _≤∑ _a:Fin 3,(216:ℝ):=by
        apply sum_le_sum
        intro a ha
        exact (mul_le_mul (actualPortTargetStrengthCoeffNorm432 (actualPortNativeGaugeField432 U)
          (o+wrap (CSide m B) z) rho sigma a)
          (actualPortPhysicalPreDressedGenMassBound432 X o U t R z b a ord)
          (actualPortEmuWordCoeffMassNonneg432 _) (by norm_num:0≤(2:ℝ))).trans_eq (by ring)
      _=_:=by norm_num
  | bilinear upper=>
    unfold actualPortPhysicalPreDressedFieldTerms432 actualPortEmuFieldCoeffBudget432
    rw [actualPortEmuWordCoeffMassFinSum432]
    simp_rw [actualPortEmuWordCoeffMassScale432,actualPortEmuWordCoeffMassMul432]
    apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact mul_le_mul (actualPortPhysicalPreDressedGenMassBound432 X o U t R z i.1 i.2.2 ord)
      (actualPortPhysicalPreDressedGenMassBound432 X o U t R z i.2.1 i.2.2 ord)
      (actualPortEmuWordCoeffMassNonneg432 _) (by norm_num:0≤(108:ℝ))

def actualPortEmuMixedCoeffBudget432(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(f:ActualPortFieldLight432):ℝ:=
  ∑g,‖Z f g‖*actualPortEmuFieldCoeffBudget432 g

theorem actualPortEmuMixedCoeffBudgetNonneg432(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(f:ActualPortFieldLight432):
    0≤actualPortEmuMixedCoeffBudget432 Z f:=by
  unfold actualPortEmuMixedCoeffBudget432
  exact sum_nonneg fun g _=>mul_nonneg (norm_nonneg _) (actualPortEmuFieldCoeffBudgetNonneg432 g)

theorem actualPortEmuMixedCoeffMassBound432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (z:Cover)(ord:Lattice.Order)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(f:ActualPortFieldLight432):
    actualPortEmuWordCoeffMass432 (actualPortEmuPhysicalPreMixedTerms432 X o U t R z ord Z f)≤actualPortEmuMixedCoeffBudget432 Z f:=by
  unfold actualPortEmuPhysicalPreMixedTerms432 actualPortEmuMixedCoeffBudget432
  rw [actualPortEmuWordCoeffMassFinSum432]
  simp_rw [actualPortEmuWordCoeffMassScale432]
  exact sum_le_sum fun g _=>mul_le_mul_of_nonneg_left
    (actualPortEmuPhysicalFieldCoeffMassBound432 X o U t R z ord g) (norm_nonneg _)

theorem actualPortEmuWholeCoeffMassBound432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (z:α→Cover)(ord:α→Lattice.Order)(f:α→ActualPortFieldLight432)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(w:List α):
    actualPortEmuWordCoeffMass432 (actualPortEmuPhysicalPreWholeTerms432 X o U t R z ord f Z w)≤
      (w.map fun i=>actualPortEmuMixedCoeffBudget432 Z (f i)).prod:=by
  induction w with
  | nil=>simp [actualPortEmuPhysicalPreWholeTerms432,actualPortEmuWordCoeffMass432]
  | cons i w ih=>
    rw [actualPortEmuPhysicalPreWholeTerms432,actualPortEmuWordCoeffMassMul432,List.map_cons,List.prod_cons]
    exact mul_le_mul (actualPortEmuMixedCoeffMassBound432 X o U t R (z i) (ord i) Z (f i)) ih
      (actualPortEmuWordCoeffMassNonneg432 _) (actualPortEmuMixedCoeffBudgetNonneg432 Z (f i))
end
end Paper
#print axioms Paper.actualPortEmuFieldCoeffBudgetNonneg432
#print axioms Paper.actualPortEmuPhysicalFieldCoeffMassBound432
#print axioms Paper.actualPortEmuMixedCoeffBudgetNonneg432
#print axioms Paper.actualPortEmuMixedCoeffMassBound432
#print axioms Paper.actualPortEmuWholeCoeffMassBound432
