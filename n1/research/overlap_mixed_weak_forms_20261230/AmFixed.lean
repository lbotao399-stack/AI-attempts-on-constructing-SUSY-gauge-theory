import AmClaim
import GoT.Lib.Move

/-!
# Any translation-invariant vector belongs to the common domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

theorem smooth_fixed {x : T.H} (h : Fixed T x) : x ∈ T.U.smooth := by
  change ContDiff ℝ ∞ fun y => T.U.trans y x
  rw [show (fun y => T.U.trans y x) = (fun _ : E4 => x) from funext h]
  exact contDiff_const

theorem preserves {B : T.H →L[ℂ] T.H}
    (h : ∀ x v, B (T.U.trans x v) = T.U.trans x (B v)) (u : T.U.smooth) :
    B (u : T.H) ∈ T.U.smooth := by
  change ContDiff ℝ ∞ fun x => T.U.trans x (B (u : T.H))
  simp_rw [← h]
  exact (B.restrictScalars ℝ).contDiff.comp (show ContDiff ℝ ∞ (fun x => T.U.trans x (u : T.H)) from u.2)

#print axioms MixedVacuum.smooth_fixed
#print axioms MixedVacuum.preserves
end MixedVacuum
