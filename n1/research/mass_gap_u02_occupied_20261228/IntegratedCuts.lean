import XuGap.LinkedDeletion
import XuGap.LawTests

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Deletions pass through arbitrary restricted Haar integrals
-/

open MeasureTheory
variable {r : XuGap.ActualU1FiniteRegulator} {W : Family r}
    {u z : SourceRow r} {c : r.gaugeConfig → ℂ} {l : List (SourceRow r)}

theorem erased_domain (d : ∀ f ∈ l, Covered r f) (i : Fin l.length) :
    InDomain r (request (l.eraseIdx i.val)) :=
  request_domain (fun f t => d f ((List.eraseIdx_sublist l i.val).subset t))

theorem cut_sum (w : FiniteReading r W) (hc : Covered r c) (hz : Covered r z)
    (d : ∀ f ∈ l, Covered r f) (i : Fin l.length) :
    RawSum r (cutIntegrand W z l i c) :=
  w.tests (erased_domain d i) (cut_factor hc hz d i)

theorem integrate_deletions (w : FiniteReading r (weighted r W)) (h : OnSupport W u z)
    (hc : Covered r c) (hz : Covered r z) (d : ∀ f ∈ l, Covered r f)
    (S : Set r.gaugeConfig) :
    expectation r (weighted r W) (request (u::l)) c S =
      ∑ i : Fin l.length, expectation r (weighted r W) (request (l.eraseIdx i.val))
        (cutFactor z l i c) S := by
  have t (i : Fin l.length) (_ : i ∈ univ) :
      Integrable (cutIntegrand (weighted r W) z l i c) ((linkMeasure r.geometry.n).restrict S) :=
    (cut_sum w hc hz d i).integrable S
  unfold expectation
  simp only [delete_links h l c]
  exact integral_finset_sum univ t

theorem dx_support (g : SourceRow r) :
    OnSupport centeredSource (dxRow r g) (dxKernel r g) :=
  fun U ha => dx_deletion ha (g U)

theorem raw_support (g : SourceRow r) :
    OnSupport original (rawEquation r g) (rawKernel r g) :=
  fun U ha => physical_deletion r U ha (g U)

theorem centered_integral {g : SourceRow r} (hc : Covered r c) (hg : Covered r g)
    (d : ∀ f ∈ l, Covered r f) (S : Set r.gaugeConfig) :
    expectation r (weighted r centeredSource) (request (dxRow r g::l)) c S =
      ∑ i : Fin l.length, expectation r (weighted r centeredSource)
        (request (l.eraseIdx i.val)) (cutFactor (dxKernel r g) l i c) S :=
  integrate_deletions (centered_source_reading _) (dx_support g)
    hc (covered_dx_kernel r hg) d S

theorem raw_integral {g : SourceRow r} (hc : Covered r c) (hg : Covered r g)
    (d : ∀ f ∈ l, Covered r f) (S : Set r.gaugeConfig) :
    tested r (request (rawEquation r g::l)) c S =
      ∑ i : Fin l.length, tested r (request (l.eraseIdx i.val))
        (cutFactor (rawKernel r g) l i c) S := by
  simpa only [same_integral] using
    integrate_deletions (original_reading _) (raw_support g) hc (covered_raw_kernel r hg) d S

#print axioms XuGap.OriginalMeasure.Occupied.erased_domain
#print axioms XuGap.OriginalMeasure.Occupied.cut_sum
#print axioms XuGap.OriginalMeasure.Occupied.integrate_deletions
#print axioms XuGap.OriginalMeasure.Occupied.dx_support
#print axioms XuGap.OriginalMeasure.Occupied.raw_support
#print axioms XuGap.OriginalMeasure.Occupied.centered_integral
#print axioms XuGap.OriginalMeasure.Occupied.raw_integral

end XuGap.OriginalMeasure.Occupied
