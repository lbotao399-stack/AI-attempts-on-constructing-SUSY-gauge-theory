import XuGap.MeasuredDeletion

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The original finite law with occupied fields, contact and Square

The conclusion is uniform as a statement at each finite stage.
It does not assert any bound independent of the regulator.
-/

open MeasureTheory
variable (r : XuGap.ActualU1FiniteRegulator)

structure OccupiedFiniteLaws : Prop where
  original_laws : OriginalFiniteLaws r
  occupied : ∀ U, gaugeDensity r.beta U ≠ 0 → AtLinks r U
  finite : FiniteReading r (weighted r (occupiedPhi r)) ∧
    FiniteReading r (weighted r (restored r)) ∧ FiniteReading r (weighted r centeredField)
  original_integral : ∀ q c S, tested r q c S =
    Complex.I ^ q.degree * expectation r (weighted r (restored r)) q c S
  matched : ∀ q c S, tested r q c S ≠ 0 →
    0 < ((linkMeasure r.geometry.n).restrict S) {U | matchedAt r q c U}
  physical_equation : DeletionLaw r original (rawEquation r) (rawKernel r)
  dx : DeletionLaw r (occupiedPhi r) (dxRow r) (dxKernel r)
  positive : ∀ S a, 0 ≤ pairIntegral r S a
  normalized : pairIntegral r Set.univ [] = 1
  complete : ∀ S, pairingTotal (pairIntegral r S) (chargeBasis r.geometry.n) =
    ∫ U in S, gaugeDensity r.beta U / partition r ∂linkMeasure r.geometry.n
  positive_products : ∀ S a b, 0 ≤ pairCorrelation r S a b
  square : ∀ l S,
    IntegrableOn (fun U => gaugeDensity r.beta U / partition r * singletonSum r l U)
      S (linkMeasure r.geometry.n) ∧
    (∫ U in S, gaugeDensity r.beta U / partition r * singletonSum r l U ∂linkMeasure r.geometry.n) =
      assign l (pairCorrelation r S)

theorem occupied_laws : OccupiedFiniteLaws r where
  original_laws := finite_laws r
  occupied := at_links r
  finite := ⟨phi_reading r,restored_reading r,centered_reading r⟩
  original_integral := integral_from_phi r
  matched := measured_match r
  physical_equation := raw_law r
  dx := phi_law r
  positive := pair_positive r
  normalized := pair_normalized r
  complete := integrated_total r
  positive_products := correlation_nonneg r
  square := integrated_square r

theorem every_occupied_stage (stages : XuGap.ActualU1FiniteStages) (j : ℕ) :
    OccupiedFiniteLaws (stages j) ∧
      ∀ q, XuGap.actualU1CutoffSource stages j q =
        Complex.I ^ q.degree *
        expectation (stages j) (weighted (stages j) (restored (stages j))) q (fun _ => 1) Set.univ :=
  ⟨occupied_laws _,original_from_phi _⟩

#print axioms XuGap.OriginalMeasure.Occupied.occupied_laws
#print axioms XuGap.OriginalMeasure.Occupied.every_occupied_stage

end XuGap.OriginalMeasure.Occupied
