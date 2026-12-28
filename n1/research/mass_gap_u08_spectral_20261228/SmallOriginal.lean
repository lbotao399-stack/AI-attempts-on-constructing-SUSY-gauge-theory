import XuGap.SmallHeights
import XuGap.RareIntegral
import XuGap.BareFlags

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Source-weighted punctured windows on the original link law

At fixed regulator, the flagged positive response tends to zero.
For varying regulators the explicit bound retains the paired integrals
on the actual joint rough and near-height event.
-/

open MeasureTheory Filter Topology
variable (r : XuGap.ActualU1FiniteRegulator)

theorem small_flag_price {W : Family r} (w : FiniteReading r (weighted r W))
    {x : SourceRow r} (hx : Measurable x) (l : List (Test r.slots)) (S : Set r.gaugeConfig)
    (d : ℝ) (t : IntegrableOn (variation r W x l) S (linkMeasure r.geometry.n)) :
    IntegrableOn (smallVariation r W x l d) S (linkMeasure r.geometry.n) ∧
    (∫ U in S, smallVariation r W x l d U ∂linkMeasure r.geometry.n) ≤
      ∫ U in S ∩ nearFlag r d, variation r W x l U ∂linkMeasure r.geometry.n := by
  obtain ⟨h,k⟩ := dominated_budget (small_measurable r w hx l d)
    (small_nonneg r W x l d) (Integrable.indicator t (near_measurable r d))
    (small_support r W x l d)
  exact ⟨h,k.trans_eq (setIntegral_indicator (near_measurable r d))⟩

theorem small_at_fixed_regulator {W : Family r} (w : FiniteReading r (weighted r W))
    {x : SourceRow r} (hx : Measurable x) (l : List (Test r.slots)) (S : Set r.gaugeConfig)
    (t : IntegrableOn (variation r W x l) S (linkMeasure r.geometry.n)) :
    Tendsto (fun d => ∫ U in S, smallVariation r W x l d U ∂linkMeasure r.geometry.n)
      (𝓝 0) (𝓝 0) :=
  vanishing_under_flag (near_measurable r) (near_empty_eventually r) t
    (small_nonneg r W x l) (small_measurable r w hx l) (small_support r W x l)

variable {x : SourceRow r} {L : ℝ}

theorem small_integrated (hx : Measurable x) (b : HasRowBound r x L)
    (l : List (Line r.geometry.n)) (S : Set r.gaugeConfig) (d : ℝ) :
    IntegrableOn (smallVariation r centeredSource x (l.map Line.row) d) S
      (linkMeasure r.geometry.n) ∧
    (∫ U in S, smallVariation r centeredSource x (l.map Line.row) d U ∂linkMeasure r.geometry.n)
      ≤ L * traceRoot (pairIntegral r (S ∩ nearFlag r d)) l := by
  obtain ⟨u,v⟩ := small_flag_price r (centered_source_reading r) hx _ S d
    (integrated_variation r hx b l S).1
  exact ⟨u,v.trans (integrated_variation r hx b l (S ∩ nearFlag r d)).2⟩

theorem small_rough (hx : Measurable x) (b : HasRowBound r x L)
    (l : List (Line r.geometry.n)) (t : ℝ) (z : Site r.geometry.n) (d : ℝ) :
    (∫ U in bareFlag r t z, smallVariation r centeredSource x (l.map Line.row) d U
      ∂linkMeasure r.geometry.n) ≤
        L * traceRoot (pairIntegral r (bareFlag r t z ∩ nearFlag r d)) l :=
  (small_integrated r hx b l _ d).2

theorem centered_small_limit (hx : Measurable x) (b : HasRowBound r x L)
    (l : List (Line r.geometry.n)) (S : Set r.gaugeConfig) :
    Tendsto (fun d => ∫ U in S, smallVariation r centeredSource x (l.map Line.row) d U
      ∂linkMeasure r.geometry.n) (𝓝 0) (𝓝 0) :=
  small_at_fixed_regulator r (centered_source_reading r) hx _ S (integrated_variation r hx b l S).1

#print axioms XuGap.OriginalMeasure.Occupied.small_flag_price
#print axioms XuGap.OriginalMeasure.Occupied.small_at_fixed_regulator
#print axioms XuGap.OriginalMeasure.Occupied.small_integrated
#print axioms XuGap.OriginalMeasure.Occupied.small_rough
#print axioms XuGap.OriginalMeasure.Occupied.centered_small_limit

end XuGap.OriginalMeasure.Occupied
