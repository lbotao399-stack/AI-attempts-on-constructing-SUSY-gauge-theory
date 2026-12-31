import BoundaryWords.ContactMirror
import LatticeMove.ReflectPoly
import LatticeMove.Shift

/-! The ordered expectation of any local microscopic polynomial is independent of its site, including sites immediately on the AP seam. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords
open scoped Matrix ComplexConjugate
variable {n : ℕ} [NeZero n] {i j : Slot n} {X Y : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {μ : Fin 4}
variable {a β m : ℝ} {x y : Site n} {P Q : Raw}

theorem order_reflect (μ : Fin 4) (X : Obs n) :
    order (mir (mirT μ) X) = mir (mirT μ) (order X) := by
  induction (mem_mon X) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    exact mirrored_order _ _
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,hx,hy]
  | smul c x _ hx => simp only [map_smul,map_smulₛₗ,hx,RingHom.id_apply]

def pointValue (a β m : ℝ) (x : Site n) (P : Raw) :=
  expect β m fun U => order (polyAt a U x P)

theorem connect (x y : Site n) : ∃ τ : Move n, τ.sgn x = 1 ∧ τ.site x = y := by
  let d (μ : Fin 4) : ℤ := ((coord y μ).val : ℤ) - (coord x μ).val
  have t (μ : Fin 4) :
      0 ≤ ((coord x μ).val:ℤ) + d μ ∧ ((coord x μ).val:ℤ) + d μ < n := by
    have e := (coord y μ).isLt
    unfold d
    omega
  obtain ⟨h,q⟩ := translate_inner t
  refine ⟨LatticeMove.translate d,h,site_ext fun μ => Fin.ext ?_⟩
  have g := q μ
  rw [show (coord x μ).val + d μ = ((coord y μ).val:ℤ) by unfold d; ring] at g
  exact_mod_cast g

theorem point_site (a β m : ℝ) (x y : Site n) (P : Raw) :
    pointValue a β m x P = pointValue a β m y P := by
  obtain ⟨τ,e,b⟩ := connect x y
  unfold pointValue
  conv_lhs => rw [← τ.expect_move]
  simp_rw [← order_move,← τ.polyAt_site _ _ _ e,b]

#print axioms BoundaryWords.order_reflect
#print axioms BoundaryWords.pointValue
#print axioms BoundaryWords.connect
#print axioms BoundaryWords.point_site

end BoundaryWords
end
