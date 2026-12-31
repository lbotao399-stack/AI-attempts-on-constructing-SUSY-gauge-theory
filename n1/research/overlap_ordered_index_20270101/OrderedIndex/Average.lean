import OrderedIndex.Site
import LatticeDag.Ordered.Mean

/-! Keep the same unnormalized gauge and Berezin numerator, with the original single vacuum denominator. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Sprint01
open LatticeCharacter
open LatticeDag.Compact MeasureTheory
namespace OrderedIndex

variable {n : ℕ} [NeZero n]

abbrev Insertion (n : ℕ) := Config n → Obs n

/-- The parameter acts on the input polynomial, before applying the ordering operator. -/
def rotated (A : Insertion n) : Insertion n := fun U => twist n Complex.I (A U)

theorem good_rotated {A : Insertion n} (h : A ∈ Good n) : rotated A ∈ Good n := by
  let L := (twist n Complex.I).toLinearMap.compLeft (Config n)
  have keep : Good n ≤ (Good n).comap L := by
    refine Submodule.span_le.2 ?_
    rintro A ⟨c,hc,w,rfl⟩
    change L (fun U => c U • w) ∈ Good n
    have eq : L (fun U => c U • w) = fun U => c U • twist n Complex.I w := by
      funext U
      exact map_smul (twist n Complex.I) _ _
    rw [eq]
    exact good_smul hc _
  exact keep h

/-- An unnormalized functional at this gauge field. -/
def density (r : ActualU1FiniteRegulator) (A : Insertion r.geometry.n) (U : r.gaugeConfig) : ℂ :=
  (gaugeDensity r.beta U : ℂ) * berezin U 0 (order (A U))

def average (r : ActualU1FiniteRegulator) (A : Insertion r.geometry.n) : ℂ :=
  expect r.beta 0 fun U => order (A U)

variable (r : ActualU1FiniteRegulator) {A B : Insertion r.geometry.n}

theorem density_integrable (ha : A ∈ Good r.geometry.n) :
    Integrable (density r A) (linkMeasure r.geometry.n) :=
  good_integrable _ _ (good_order ha)

theorem average_add (ha : A ∈ Good r.geometry.n) (hb : B ∈ Good r.geometry.n) :
    average r (A + B) = average r A + average r B := by
  unfold average
  simp only [Pi.add_apply, map_add]
  exact expect_add _ _ (good_order ha) (good_order hb)

theorem average_smul (c : ℂ) (A : Insertion r.geometry.n) :
    average r (c • A) = c * average r A := by
  unfold average
  simp only [Pi.smul_apply, map_smul]
  exact expect_smul _ _ c _

theorem average_sub (ha : A ∈ Good r.geometry.n) (hb : B ∈ Good r.geometry.n) :
    average r (A - B) = average r A - average r B := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B, average_add r ha ((Compact.Good _).smul_mem _ hb),
    average_smul, neg_one_mul, sub_eq_add_neg]

end OrderedIndex

#print axioms OrderedIndex.good_rotated
#print axioms OrderedIndex.density_integrable
#print axioms OrderedIndex.average_add
#print axioms OrderedIndex.average_smul
#print axioms OrderedIndex.average_sub
