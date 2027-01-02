import ActualExplicitCUnitReadJan02
import ActualSmallOneMayerBoundJan02

/-! Actual long/failed C2/C3/C4 pointwise price on the original declared
good/hard support. Unlike the compact all-fill bound, this retains the
physical curvature power t in the exact numerical record. This is a
source candidate pending native elaboration of the imported declarations.
-/
noncomputable section
namespace Step17Source.Occupied.ExplicitRawC234Jan02

open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitGaugeOwnerOptionalJan02
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
open scoped BigOperators Matrix

variable {N : ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩

/-- Genuine declared old support can be larger than fresh canonical
geometry. Its own canonicalIn and endpointIn prove each actual based
coordinate small, without substituting a smaller good test. -/
theorem actualDeclaredCLeafGoodPriceJan02
    (cut : Paper.Lattice N) (R : ActualCScalarRecord N)
    (D : ActualCDeclaredGeometry cut R) (U : Config N.val) (t : ℝ)
    (hg : actualOldOccupiedIncomingGood432 U t D.support = true)
    (j : Fin (actualCScalarDegree R)) (c : Fin 3) :
    ‖actualFreshCBasedNumericalValueJan02 (actualCScalarFreshGeometry R)
      (actualNativeFieldToPaper N cut U) j c‖ ≤ t := by
  let G := actualCScalarFreshGeometry R
  have hf := actualCGuardGoodFromReadSupport U t D.support
    (actualCGuardRegisteredFace cut G.root (G.route j) (G.plane j))
    D.numerical ((actualFreshC_face_links cut G j).trans D.canonicalIn)
    D.endpointIn hg
  have ha := actualCGuardRegisteredFaceAxes cut G.root (G.route j) (G.plane j)
  change chord (plaquetteGroup U ((siteEquiv N cut).symm
      (actualOccupiedPaperRouteEnd G.root (G.route j)))
    (orderedFaceAxis (actualCGuardRegisteredFace cut G.root (G.route j) (G.plane j)).2 0)
    (orderedFaceAxis (actualCGuardRegisteredFace cut G.root (G.route j) (G.plane j)).2 1)) ≤ t at hf
  rw [ha.1,ha.2] at hf
  exact actualCGuardBasedValueFromNativeGood cut U G.root (G.route j)
    (G.plane j).val.1 (G.plane j).val.2 1 (by norm_num) c t hf

/-- One actual numbered record, not a new color or signed-channel sum. -/
def actualDeclaredCRawGoodUnitPriceJan02 (R : ActualCScalarRecord N) (t : ℝ) : ℝ :=
  match R with
  | .inl r => 3*|r.coeff|*t^2
  | .inr (.inl r) => (∑cs : Fin 3 → Fin 3, |r.coeff*r.tint cs|)*t^3
  | .inr (.inr r) => (∑cs : Fin 4 → Fin 3, |r.coeff*r.tint cs|)*t^4

theorem actualDeclaredCRawGoodUnitPrice_nonnegJan02
    (R : ActualCScalarRecord N) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ actualDeclaredCRawGoodUnitPriceJan02 R t := by
  rcases R with r|r|r <;> unfold actualDeclaredCRawGoodUnitPriceJan02 <;> positivity

theorem actualDeclaredCRawGoodUnitBoundJan02
    (cut : Paper.Lattice N) (R : ActualCScalarRecord N)
    (D : ActualCDeclaredGeometry cut R) (U : Config N.val) (t : ℝ)
    (ht : 0 ≤ t)
    (hg : actualOldOccupiedIncomingGood432 U t D.support = true) :
    ‖actualCOuterUnitValue R (actualNativeFieldToPaper N cut U)‖ ≤
      actualDeclaredCRawGoodUnitPriceJan02 R t := by
  have h := actualDeclaredCLeafGoodPriceJan02 cut R D U t hg
  rcases R with r|r|r
  · have hr : ∀j : Fin 2, ∀c : Fin 3,
        ‖actualStationaryBasedValue (actualNativeFieldToPaper N cut U)
          r.root (actualOldLoopC2Based432 r j) c‖ ≤ t := by
      intro j c
      exact h j c
    unfold actualCOuterUnitValue actualOldLoopC2Value432 actualDeclaredCRawGoodUnitPriceJan02
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ |r.coeff| * ∑c : Fin 3,
          ‖actualStationaryBasedValue (actualNativeFieldToPaper N cut U) r.root
             (actualOldLoopC2Based432 r 0) c *
            actualStationaryBasedValue (actualNativeFieldToPaper N cut U) r.root
             (actualOldLoopC2Based432 r 1) c‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
      _ ≤ |r.coeff| * ∑_c : Fin 3, t^2 := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply Finset.sum_le_sum
        intro c _
        rw [norm_mul,pow_two]
        exact mul_le_mul (hr 0 c) (hr 1 c) (norm_nonneg _) ht
      _ = _ := by simp; ring
  · unfold actualCOuterUnitValue
    rw [actualFreshC3OriginalUnitJan02]
    unfold actualFreshC3RecordUnitJan02 actualDeclaredCRawGoodUnitPriceJan02
    rw [Finset.mul_sum,Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro cs _
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_mul,norm_prod]
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    calc
      _ ≤ ∏j : Fin 3, t := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => h j (cs j))
      _ = _ := by simp
  · unfold actualCOuterUnitValue
    rw [actualFreshC4OriginalUnitJan02]
    unfold actualFreshC4RecordUnitJan02 actualDeclaredCRawGoodUnitPriceJan02
    rw [Finset.mul_sum,Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro cs _
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_mul,norm_prod]
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    calc
      _ ≤ ∏j : Fin 4, t := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => h j (cs j))
      _ = _ := by simp

/-- The actual raw selected exponent's good=false branch is zero.
This is a genuine uniform per-ticket cap on the original raw good/hard
source; owner/rare and true path-root weights are paid separately. -/
theorem actualDeclaredCRawGoodMayerBoundJan02
    (cut : Paper.Lattice N) (R : ActualCScalarRecord N)
    (D : ActualCDeclaredGeometry cut R) (U : Config N.val) (t hard : ℝ)
    (ht : 0 ≤ t) (hh : 0 ≤ hard ∧ hard ≤ 1) (pref : ℂ)
    (hsmall : ‖pref‖ * actualDeclaredCRawGoodUnitPriceJan02 R t ≤ 1) :
    ‖Complex.exp (selectedScalarExponent false
        (actualOldOccupiedIncomingGood432 U t D.support) hard 0 pref
        (actualCOuterUnitValue R (actualNativeFieldToPaper N cut U))) - 1‖ ≤
      2 * (‖pref‖ * actualDeclaredCRawGoodUnitPriceJan02 R t) := by
  by_cases hg : actualOldOccupiedIncomingGood432 U t D.support = true
  · simpa [selectedScalarExponent,hg] using
      (actualSmallProfileExponentBoundJan02 pref
        (actualCOuterUnitValue R (actualNativeFieldToPaper N cut U)) hard
        (actualDeclaredCRawGoodUnitPriceJan02 R t) hh
        (actualDeclaredCRawGoodUnitBoundJan02 cut R D U t ht hg) hsmall)
  · have hn := actualDeclaredCRawGoodUnitPrice_nonnegJan02 R t ht
    simpa [selectedScalarExponent,hg] using
      (show 0 ≤ 2 * (‖pref‖ * actualDeclaredCRawGoodUnitPriceJan02 R t) by positivity)

end Step17Source.Occupied.ExplicitRawC234Jan02
