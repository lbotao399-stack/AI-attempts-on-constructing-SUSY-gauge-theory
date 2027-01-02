import ExactContacts.FluxEdge
import ExactContacts.SiteAction
import ExactContacts.SiteChord
import ExactContacts.Translations

/-! # The site action has its exact translation-averaged value in both vacua -/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open LatticeGap LatticeGap.Xi LatticeMove LatticeDag.Exchange
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativePSU2947 XuGap.MagneticGrid
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open ExactContacts.Marked ExactContacts.Curvature
namespace ExactContacts.FluxShift

variable {n : ℕ} [NeZero n]

open scoped Matrix.L2OpNorm
open Fluctuation
attribute [local instance] Radial.linkProb

def localDeficit (P : Bool) (x : Site n) (A : Config n) : ℝ :=
  if P then siteAction (Magnetic.embed x) (Magnetic.lift A) else siteAction x A

theorem local_nonneg (P : Bool) (x : Site n) (A : Config n) : 0 ≤ localDeficit P x A := by
  unfold localDeficit
  split <;> exact Fluctuation.site_nonneg _ _

theorem local_continuous (P : Bool) (x : Site n) : Continuous (localDeficit P x) := by
  cases P
  · exact site_cont _
  exact (site_cont _).comp LatticeDag.Periodic.lift_continuous

theorem local_sum (P : Bool) (A : Config n) :
    ∑ x, localDeficit P x A = deficit P A := by
  rw [deficit_eq]
  cases P <;> rfl

theorem local_face (P : Bool) (x : Site n) (A : Config n) {i j : Fin 4} (h : i < j) :
    ‖1 - Curvature.face P A x i j‖^2 ≤ 2 * localDeficit P x A := by
  cases P
  · exact ordered_bound A x h
  exact ordered_bound (Magnetic.lift A) (Magnetic.embed x) h

theorem local_move (d : Fin 4 → ℤ) (x : Site n) (A : Config n) :
    localDeficit true x (move d A) = localDeficit true (shiftSite d x) A := by
  simp only [localDeficit,if_true,siteAction]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  · next h => rw [move_square d A x h.ne]
  · rfl

theorem local_equal (b : Geometry) (β : ℝ) (x y : Site b.n) :
    (∫ A, localDeficit true y A * Curvature.weight true β A ∂linkMeasure b.n) =
      ∫ A, localDeficit true x A * Curvature.weight true β A ∂linkMeasure b.n := by
  let d : Fin 4 → ℤ := fun i => (coord (y-x) i).val
  have t : shiftSite d x = y := by
    change (Fluctuation.shift (y-x)).site x = _
    rw [shift_site,add_sub_cancel]
  have k := move_average b d β (localDeficit true x)
  simp only [local_move,t] at k
  exact k

theorem local_integrable (b : Geometry) (P : Bool) (β : ℝ) (x : Site b.n) :
    Integrable (fun A => localDeficit P x A * Curvature.weight P β A) (linkMeasure b.n) :=
  ((local_continuous P x).mul (Curvature.weight_continuous b P β)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem local_integral (b : Geometry) (P : Bool) (β : ℝ) (x : Site b.n) :
    (b.n:ℝ)^4 * (∫ A, localDeficit P x A * Curvature.weight P β A ∂linkMeasure b.n) =
      ∫ A, deficit P A * Curvature.weight P β A ∂linkMeasure b.n := by
  cases P
  · exact site_integral b β x
  simp_rw [←local_sum,Finset.sum_mul]
  rw [integral_finset_sum _ fun y _ => local_integrable b true β y]
  simp only [local_equal b β x,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card (Site b.n) = b.n^4 by simp [Site]; ring,Nat.cast_pow]

end ExactContacts.FluxShift
