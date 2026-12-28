import XuGap.OccupiedAtLinks

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The same deletion law in both presentations
-/

open MeasureTheory
variable (r : XuGap.ActualU1FiniteRegulator)

structure DeletionLaw (W : Family r) (u z : SourceRow r → SourceRow r) : Prop where
  equation : ∀ (g : SourceRow r) (c : r.gaugeConfig → ℂ) (l : List (SourceRow r)) S,
    Covered r g → Covered r c → (∀ f ∈ l, Covered r f) →
    expectation r (weighted r W) (request (u g::l)) c S =
      ∑ i : Fin l.length, expectation r (weighted r W) (request (l.eraseIdx i.val))
        (cutFactor (z g) l i c) S
  necessary : ∀ (g : SourceRow r) (c : r.gaugeConfig → ℂ) (l : List (SourceRow r)) S,
    Covered r g → Covered r c → (∀ f ∈ l, Covered r f) →
    expectation r (weighted r W) (request (u g::l)) c S ≠ 0 →
    ∃ i : Fin l.length,
      expectation r (weighted r W) (request (l.eraseIdx i.val)) (cutFactor (z g) l i c) S ≠ 0 ∧
      0 < ((linkMeasure r.geometry.n).restrict S) {U | activeCut (z g) l i c U}
  exact_cut : ∀ (g : SourceRow r) (c : r.gaugeConfig → ℂ) (l : List (SourceRow r))
    (i : Fin l.length) U, modeCount r U = (l.eraseIdx i.val).length →
    (cutIntegrand (weighted r W) (z g) l i c U ≠ 0 ↔ activeCut (z g) l i c U)

theorem raw_law : DeletionLaw r original (rawEquation r) (rawKernel r) where
  equation := fun g _ _ S hg hc d =>
    integrate_deletions (original_reading r) (raw_support g) hc (covered_raw_kernel r hg) d S
  necessary := fun g _ _ S hg hc d =>
    measured_cut (original_reading r) (raw_support g) (support_original r)
      hc (covered_raw_kernel r hg) d S
  exact_cut := fun _ _ _ i U => exact_raw_cut i U

theorem phi_law : DeletionLaw r (occupiedPhi r) (dxRow r) (dxKernel r) := by
  rw [phi_source]
  exact {
    equation := fun _ _ _ S hg hc d => centered_integral hc hg d S
    necessary := fun g _ _ S hg hc d =>
      measured_cut (centered_source_reading r) (dx_support g) (support_centered r)
        hc (covered_dx_kernel r hg) d S
    exact_cut := fun _ _ _ i U => exact_dx_cut i U
  }

#print axioms XuGap.OriginalMeasure.Occupied.raw_law
#print axioms XuGap.OriginalMeasure.Occupied.phi_law

end XuGap.OriginalMeasure.Occupied
