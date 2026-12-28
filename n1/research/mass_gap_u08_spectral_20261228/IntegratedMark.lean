import XuGap.MarkedReading

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The original marked-pair estimate on each gauge region

H multiplies only the coordinate response. K appears only beside
a removed spectator. Both prices use positive paired integrals
on the same event, with the same denominator.
-/

open MeasureTheory

variable (r : XuGap.ActualU1FiniteRegulator)
    {w : Mark r} {x : SourceRow r} {H K L : ℝ}

def markedRate (L H K : ℝ) (y : Line r.geometry.n) (l : List (Line r.geometry.n))
    (S : Set r.gaugeConfig) :=
  L * (H * traceRoot (pairIntegral r S) (y :: l) + K * replacementRoot (pairIntegral r S) y l)

theorem marked_budget (a : AdmissibleMark r w H K) (b : HasRowBound r x L)
    (y : Line r.geometry.n) (l : List (Line r.geometry.n)) (S : Set r.gaugeConfig) :
    Budget ((linkMeasure r.geometry.n).restrict S)
      (markedReading r w x y.row (l.map Line.row)) (markedRate r L H K y l S) := by
  have u := (marked_response_budget r y l S).scale a.cap
  have v := (replacement_budget r y l S).scale a.slope
  exact ((u.add v).scale b.1).weaken (markedReading_bound r a b _ _)

theorem marked_integral (a : AdmissibleMark r w H K) (hx : Measurable x) (b : HasRowBound r x L)
    (y : Line r.geometry.n) (l : List (Line r.geometry.n)) (S : Set r.gaugeConfig) :
    IntegrableOn (markedReading r w x y.row (l.map Line.row)) S (linkMeasure r.geometry.n) ∧
    (∫ U in S, markedReading r w x y.row (l.map Line.row) U ∂linkMeasure r.geometry.n) ≤
      markedRate r L H K y l S :=
  (marked_budget r a b y l S).integrate (markedReading_measurable r a hx _ _)
    (markedReading_nn r _ _ _ _)

def sharpMark (d : r.gaugeConfig → ℝ) : Mark r :=
  fun U s => if d U ≤ Real.sqrt s then 1 else 0

theorem sharp_admissible {d : r.gaugeConfig → ℝ} {δ : ℝ}
    (hd : Measurable d) (hδ : 0 < δ) (b : ∀ U, δ ≤ d U) :
    AdmissibleMark r (sharpMark r d) 1 δ⁻¹ := by
  have p := inv_nonneg.mpr hδ.le
  refine ⟨?_,zero_le_one,p,?_⟩
  · intro s hs
    exact Measurable.ite (measurableSet_le hd (Real.continuous_sqrt.measurable.comp hs))
      measurable_const measurable_const
  · intro U
    refine ⟨fun _ h => ((mem_positive r).mp h).2,zero_le_one,p,?_,?_⟩
    · intro s _
      unfold sharpMark
      split <;> simp
    · intro s _
      unfold sharpMark
      split
      · next h =>
        rw [norm_one,← div_eq_inv_mul,one_le_div hδ]
        exact (b U).trans h
      · rw [norm_zero]
        exact mul_nonneg p (Real.sqrt_nonneg _)

theorem sharp_marked_integral {δ : ℝ} (hδ : 0 < δ) (hx : Measurable x) (b : HasRowBound r x L)
    (y : Line r.geometry.n) (l : List (Line r.geometry.n)) (S : Set r.gaugeConfig) :
    (∫ U in S, markedReading r (sharpMark r (fun _ => δ)) x y.row (l.map Line.row) U
      ∂linkMeasure r.geometry.n) ≤
      markedRate r L 1 δ⁻¹ y l S :=
  (marked_integral r (sharp_admissible r measurable_const hδ (fun _ => le_rfl))
    hx b y l S).2

#print axioms XuGap.OriginalMeasure.Occupied.marked_budget
#print axioms XuGap.OriginalMeasure.Occupied.marked_integral
#print axioms XuGap.OriginalMeasure.Occupied.sharp_admissible
#print axioms XuGap.OriginalMeasure.Occupied.sharp_marked_integral

end XuGap.OriginalMeasure.Occupied
