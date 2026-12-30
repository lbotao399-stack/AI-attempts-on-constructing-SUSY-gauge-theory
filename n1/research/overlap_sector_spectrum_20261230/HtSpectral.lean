import HtData
import ChVBorel
import ChVHeat

/-! Symmetry, invariance and the doubling of Euclidean time. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
open GoT GoT.Theory ChiralValues MixedVacuum
namespace SectorHeat
variable {T : Theory} (B : T.U.BorelCalculus) {t : ℝ}

theorem heat_symmetric (ht : 0 ≤ t) (x y : T.H) :
    ⟪x,B.read (heat t) y⟫_ℂ = ⟪B.read (heat t) x,y⟫_ℂ := by
  have e : (fun p => conj (heat t p)) = heat t := by
    funext p
    simp only [heat, Complex.conj_ofReal]
  rw [B.star _ (heat_bdd ht),e]

theorem heat_fixed (ht : 0 ≤ t) {x : T.H} (hx : Fixed T x) :
    B.read (heat t) x = x := by
  apply ext_inner_right ℂ
  intro y
  rw [← heat_symmetric B ht, symbol_fixed B (heat_bdd ht) hx, heat_origin, one_mul]

theorem heat_square (ht : 0 ≤ t) (x : T.H) :
    ‖B.read (heat t) x‖ ^ 2 = (⟪x,B.read (heat (t+t)) x⟫_ℂ).re := by
  rw [(heat_semigroup (T := T) B).2.2 t t ht ht, ContinuousLinearMap.mul_apply,
    heat_symmetric B ht]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

#print axioms SectorHeat.heat_symmetric
#print axioms SectorHeat.heat_fixed
#print axioms SectorHeat.heat_square
end SectorHeat
