import XuGap.PhysicalWindows
import XuGap.ExactThreshold
import XuGap.IntegratedMark
import XuGap.OccupiedLaws

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Actual finite-stage window identities and positive prices

No common bound on the trace prices over a sequence is assumed or
proved here. In particular the window limits are inside each stage.
-/

open MeasureTheory

variable (r : XuGap.ActualU1FiniteRegulator)

structure SpectralFiniteLaws : Prop where
  occupied : OccupiedFiniteLaws r
  windows : ∀ q, InDomain r q → ∀ S,
    WindowLaws r original q S ∧ WindowLaws r bareSource q S ∧ WindowLaws r centeredSource q S
  measured : ∀ (q : XuGap.ActualU1FiniteSourceRequest r), InDomain r q →
    ∀ (m : TupleMark r) (H : ℝ), tupleBorel r m → tupleCap r m H →
      XuGap.actualU1SourceFunctional r q = Complex.I ^ q.degree *
        (tupleIntegral r bareSource m (occurrences q) [] Set.univ +
         tupleIntegral r bareSource (1-m) (occurrences q) [] Set.univ)
  high : ∀ (x : SourceRow r) (y : Test r.slots) (L d : ℝ), 0 < d → Measurable x →
    HasRowBound r x L →
      (∫ U, highVariation r x y d U ∂linkMeasure r.geometry.n) ≤ L * rowLength y / d
  contact : ∀ (x : SourceRow r) (y : Test r.slots) (L : ℝ), Measurable x →
    HasRowBound r x L →
      (∫ U, contactVariation r x y U ∂linkMeasure r.geometry.n) ≤ L * rowLength y
  marked : ∀ (w : Mark r) (x : SourceRow r) (H K L : ℝ), AdmissibleMark r w H K →
    Measurable x → HasRowBound r x L → ∀ (y : Line r.geometry.n) (l : List (Line r.geometry.n)) S,
    (∫ U in S, markedReading r w x y.row (l.map Line.row) U ∂linkMeasure r.geometry.n) ≤
      markedRate r L H K y l S
  near : ∀ (xs : List (SourceRow r)) L, rowSetBorel xs → productCap r xs L →
    ∀ (l : List (Line r.geometry.n)) S d,
      massIntegral r centeredSource (nearMark r d) xs (fixedRows r (l.map Line.row)) S ≤
        L * traceRadicals l xs.length (pairIntegral r (S ∩ nearFlag r d))
          (pairIntegral r (S ∩ nearFlag r d))

theorem spectral_laws : SpectralFiniteLaws r where
  occupied := occupied_laws r
  windows := all_physical_windows r
  measured q d _ _ a b := actual_tuple_via_source r q d a b
  high _ y _ _ d a b := global_high r d a b y
  contact _ y _ a b := global_contact r a b y
  marked _ _ _ _ _ a b c y l S := (marked_integral r a b c y l S).2
  near _ _ p c := near_mass_positive r p c

theorem every_spectral_stage (stages : XuGap.ActualU1FiniteStages) (j : ℕ) :
    SpectralFiniteLaws (stages j) := spectral_laws _

#print axioms XuGap.OriginalMeasure.Occupied.spectral_laws
#print axioms XuGap.OriginalMeasure.Occupied.every_spectral_stage

end XuGap.OriginalMeasure.Occupied
