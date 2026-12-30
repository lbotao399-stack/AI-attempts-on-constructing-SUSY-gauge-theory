import VaClaim
import VaMotion

/-!
# Only the order-zero field estimate is needed on the invariant space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorValue
variable {T : Theory}

theorem on_fixed : BoundClaim := by
  intro T b V
  obtain ⟨N,r⟩ := b V
  obtain ⟨C,s,d⟩ := r 0
  refine ⟨|C|,s,abs_nonneg _,?_⟩
  intro h v hv
  have q := d h v
  rw [fixed_energy hv,PoincareRep.energy,pow_zero,Module.End.one_apply] at q
  exact q.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (apply_nonneg _ _)) (norm_nonneg _))

theorem coeff_bound (b : OnFixed T) (V : T.L) {v : T.U.smooth} (h : Fixed T v)
    (w : T.U.smooth) :
    ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ f,
      ‖coefficient T V v w f‖ ≤ C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f := by
  obtain ⟨C,s,_,d⟩ := b V
  refine ⟨‖(w : T.H)‖ * C * ‖(v : T.H)‖,s,fun f => ?_⟩
  refine (norm_inner_le_norm (𝕜 := ℂ) (w : T.H) (T.field V f v : T.H)).trans ?_
  exact (mul_le_mul_of_nonneg_left (d f v h) (norm_nonneg _)).trans_eq (by ring)

#print axioms SectorValue.on_fixed
#print axioms SectorValue.coeff_bound
end SectorValue
