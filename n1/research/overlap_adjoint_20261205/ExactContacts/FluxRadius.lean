import ExactContacts.FluxEdge
import ExactContacts.Translations
import ExactContacts.BaseComparison

/-! # The physical tail at one fixed site -/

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

theorem radius_translation (d : Fin 4 → ℤ) (x y : Site n) :
    radius (shiftSite d x) (shiftSite d y) = radius x y := by
  let t := fun i => ((turns d y i - turns d x i : ℤ) : ℝ)
  have m : t ∈ translations := ⟨turns d y - turns d x,rfl⟩
  have h : fraction (shiftSite d x) - fraction (shiftSite d y) =
      fraction x - fraction y + t := by
    funext i
    have u := congrArg (fun z : ℤ => (z:ℝ)) (turn_value d x i)
    have v := congrArg (fun z : ℤ => (z:ℝ)) (turn_value d y i)
    dsimp only [Pi.sub_apply,Pi.add_apply,fraction,t]
    push_cast at u v ⊢
    rw [u,v]
    have p : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    field_simp
    ring
  rw [radius,h,periodic_dist _ _ m]
  rfl

theorem radius_add (x y z : Site n) : radius (x+z) (y+z) = radius x y := by
  rw [← Fluctuation.shift_site,← Fluctuation.shift_site]
  exact radius_translation (fun i => (coord z i).val) x y

theorem edge_add (e : Even n) (β : ℝ) (x y z : Site n) :
    Marked.edge β (x+z) (y+z) = Marked.edge β x y := by
  rw [← Fluctuation.shift_site,← Fluctuation.shift_site]
  exact edge_translation e (fun i => (coord z i).val) β x y

theorem edge_displacement (e : Even n) (β : ℝ) (x y : Site n) :
    Marked.edge β x y = Marked.edge β 0 (y-x) := by
  simpa using edge_add e β 0 (y-x) x

theorem row_eq (e : Even n) (β r : ℝ) (x : Site n) :
    (∑ y : Site n, if r ≤ radius x y then Marked.edge β x y else 0) =
      ∑ z : Site n, if r ≤ radius 0 z then Marked.edge β 0 z else 0 := by
  rw [← Equiv.sum_comp (Equiv.addRight x)]
  refine Finset.sum_congr rfl fun z _ => ?_
  have a := radius_add 0 z x
  have b := edge_add e β 0 z x
  rw [zero_add] at a b
  rw [Equiv.coe_addRight,a,b]

theorem fixed_tail (e : Even n) (β r : ℝ) :
    undividedTail (n:=n) β r = (n:ℝ)^4 *
      ∑ z : Site n, if r ≤ radius 0 z then Marked.edge β 0 z else 0 := by
  simp only [undividedTail,row_eq e,Finset.sum_const,Finset.card_univ,
    show Fintype.card (Site n) = n^4 by simp [Site]; ring,nsmul_eq_mul,Nat.cast_pow]

end ExactContacts.FluxShift
