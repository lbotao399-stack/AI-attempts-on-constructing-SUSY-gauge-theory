import CompactCoefficientLimits
import ProductAverage

/-! Exact actual microscopic connected-log coboundary and scalar cell average
(5), on the physical product-profile carrier. The already constructed finite
residue average PC is used; no independent averaged scalar is introduced. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Log
open Step17Prep.Subset Step17Prep.Exponent Step17Prep.TranslationAverage
open Step17Prep.Product Step17Prep.NoWrap Step18.Canonical Filter
open scoped Topology BigOperators
variable {L : Type}

/-- Literal augmentation commutes with positionwise grade-preserving maps. -/
theorem pullback_aug (t : L → L) (Z : Coeff L) : pullback t (aug Z) = aug (pullback t Z) := by
  funext w
  cases w <;> simp [aug,pullback,oneCoeff]

theorem pullback_even (grade : L → Bool) (t : L → L) (ht : ∀ a,grade (t a) = grade a)
    (F : Coeff L) (hF : EvenCoeff grade F) : EvenCoeff grade (pullback t F) := by
  intro w hw
  have h := hF (w.map t) hw
  rwa [oddCount_map grade t ht w] at h

/-- Literal finite connected logarithm commutes with transport of all actual
profiles, because its ordered powers and positional degree do. -/
theorem pullback_log (grade : L → Bool) (t : L → L) (ht : ∀ a,grade (t a) = grade a) (Z : Coeff L) :
    pullback t (actualLog grade Z) = actualLog grade (pullback t Z) := by
  funext w
  unfold pullback actualLog
  rw [List.length_map,truncLog_apply,truncLog_apply]
  apply Finset.sum_congr rfl
  intro n hn
  have h := congrFun (pullback_power grade t ht (aug Z) (n+1)) w
  rw [pullback_aug] at h
  exact congrArg (fun z : ℂ => (((-1:ℂ)^n)*((n+1:ℕ):ℂ)⁻¹)*z) h

/-- Actual translated connected coefficient difference, with the literal
microscopic mesh action on the same product-profile word. Zns's invariance is
physical input (3); C need not have any cutoff convergence or microscopic
invariance. -/
theorem product_connected_shift (a : ℝ) (C Zns : Coeff Letter)
    (c0 : C []=0) (ce : EvenCoeff grade C) (hns : UnitEven grade Zns)
    (hnsi : ProductMicroInvariant a Zns) (d : IntegerVector) (w : List Letter) :
    actualLog grade (conv grade (actualExp grade (-C)) Zns) ((productTranslation a).act d w) -
      actualLog grade (conv grade (actualExp grade (-C)) Zns) w =
      C w-C ((productTranslation a).act d w) := by
  let t := translateLetter (Step17Prep.meshVector a d)
  have ht : ∀ x, grade (t x) = grade x := translateLetter_grade _
  let Ct := pullback t C
  have hCt0 : Ct []=0 := c0
  have hCte : EvenCoeff grade Ct := pullback_even grade t ht C ce
  have hZns : pullback t Zns = Zns := funext (hnsi d)
  have he : pullback t (conv grade (actualExp grade (-C)) Zns) =
      conv grade (actualExp grade (-Ct)) Zns := by
    rw [pullback_conv grade t ht,pullback_actualExp grade t ht,pullback_neg,hZns]
  have hK := congrFun (pullback_log grade t ht (conv grade (actualExp grade (-C)) Zns)) w
  change pullback t (actualLog grade (conv grade (actualExp grade (-C)) Zns)) w - _ = C w-Ct w
  rw [hK,he]
  exact congrFun (connected_shift_difference grade C Ct Zns c0 hCt0 ce hCte hns) w

/-- The exact actual finite D=C-PC=(PK)-K, with K the literal finite logarithm
of the already-subtracted normalized source. The microscopic residue classes
and averaging constant are those already checked in ResidueAverage. -/
theorem actual_connected_average (a : ℝ) (M : ℕ+) (C Zns : Coeff Letter)
    (c0 : C []=0) (ce : EvenCoeff grade C) (hns : UnitEven grade Zns)
    (hnsi : ProductMicroInvariant a Zns) :
    let A := averagedFiniteSource a M C Zns c0 ce
    let K := actualLog grade A.oldSource
    A.delta = averagedScalar a M K-K := by
  dsimp only
  symm
  exact product_averaged_coboundary a M C _ (product_connected_shift a C Zns c0 ce hns hnsi)

/-- The third identity in (5), including the exponential of the averaged
CONNECTED coefficient, not the average of full expectations. -/
theorem actual_newSource_exp_averageLog (a : ℝ) (M : ℕ+) (C Zns : Coeff Letter)
    (c0 : C []=0) (ce : EvenCoeff grade C) (hns : UnitEven grade Zns)
    (hnsi : ProductMicroInvariant a Zns) :
    let A := averagedFiniteSource a M C Zns c0 ce
    A.newSource = actualExp grade (averagedScalar a M (actualLog grade A.oldSource)) := by
  let A := averagedFiniteSource a M C Zns c0 ce
  let Z := A.oldSource
  let K := actualLog grade Z
  change A.newSource = actualExp grade (averagedScalar a M K)
  have hZ : UnitEven grade Z := conv_unit_even grade _ Zns
    (exp_unit_even grade (-C) (by simp [c0]) (even_neg grade C ce)) hns
  have hD : A.delta = averagedScalar a M K-K := actual_connected_average a M C Zns c0 ce hns hnsi
  have hsum : A.delta+K = averagedScalar a M K := by rw [hD]; abel
  rw [A.correction_identity]
  change conv grade (actualExp grade A.delta) Z = _
  rw [← exp_log grade Z hZ,← actualExp_add grade A.delta K A.delta_zero
    (actualLog_zero grade Z) A.delta_even (actualLog_even grade Z hZ.2),hsum]

#print axioms pullback_log
#print axioms product_connected_shift
#print axioms actual_connected_average
#print axioms actual_newSource_exp_averageLog
end Step17Prep.Log
