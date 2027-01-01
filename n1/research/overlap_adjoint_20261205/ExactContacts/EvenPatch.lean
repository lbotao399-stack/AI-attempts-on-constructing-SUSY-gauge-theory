import ExactContacts.PhysicalKernel
import ExactContacts.EntryPatch
import ExactContacts.KernelSum

/-!
# The opposite gap and the reduced gap for the actual operator

The concentration and gap estimates hold uniformly throughout the
patch. The lower bound on the gauge weight holds for every β ≥ 0.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open Module
open XuGap.MagneticGrid (Selection Fields)
open scoped Matrix.L2OpNorm
variable {s : Selection} {B C : ℝ} {U : Config n}

variable {ρ : ℝ} (r : 0 < ρ)
  (g : EvenTime s (meshCost (chartPrice s) ρ n) n)
  (v : (chartPrice s + 4*ρ*n)*(n:ℝ)⁻¹^2 ≤ 1/960)
  (t : U ∈ patch (XuGap.MagneticGrid.reference s.ε n) (ρ/n))

include t v in
theorem patch_gauge {β : ℝ} (a : 0 ≤ β) :
    0 < Magnetic.gaugeDensity β U := by
  rw [← gauge_eq]
  exact (gaugeFloor_pos _ _ _).trans_le
    (gauge_margin a v (expanded_chart (reference_chart s _) t))

include r g v t

theorem patch_control :
    ColumnControl s |2*meshCost (chartPrice s) ρ n+s.D| (fineOccupied (seam U) 1) ∧
    finrank ℂ (occupied (fineOccupied (seam U) 1)) + 4 = 6*n^4 ∧
    (∀ u ∈ (physicalPlus n)ᗮ, s.ε/(96*(n:ℝ)) * ‖u‖ ≤
      ‖u - onFields (fineOccupied (seam U) 1) u‖) := by
  have e : twistedGauge 0 U ≠ 0 := (gauge_eq _ _).trans_ne (patch_gauge v t le_rfl).ne'
  let d := centeredFine e (chart_positive s).le r.le (reference_chart s n) t
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have q := own_center (XuGap.MagneticGrid.reference s.ε n) (by positivity : 0 < (n:ℝ)⁻¹^4)
  have z : d.F = fineOccupied (seam U) 1 :=
    centered_projection e (chart_positive s).le r.le (reference_chart s n) t
  rw [← z]
  obtain ⟨a,b,_⟩ := g.control d q
  exact ⟨a,b,(g.rank d q).2⟩

theorem patch_kernel :
    FourPositive (Magnetic.overlap U) ∧
    ∀ w, (∀ v, Magnetic.overlap U *ᵥ v = 0 → star v ⬝ᵥ w = 0) →
      (s.ε / 192 / n)^2 * ∑ i, ‖w i‖^2 ≤ ∑ i, ‖(Magnetic.overlap U *ᵥ w) i‖^2 := by
  have d := (patch_control r g v t).1
  exact ⟨physical_four d,physical_reduced d⟩

end ExactContacts.Marked
