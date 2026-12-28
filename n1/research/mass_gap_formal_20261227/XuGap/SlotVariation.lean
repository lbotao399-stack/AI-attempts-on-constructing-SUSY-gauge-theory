import XuGap.AnalyticRows

/-!
# Differentiate both ordered tensor inputs at a fixed angular mode
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

attribute [local instance] angularHilbert_finite
variable {d m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

variable {T : PolynomialRows V d m} {S : Momentum ≃ₗᵢ[ℝ] Momentum}
    {D : Module.End ℂ V} {K : Module.End ℂ (SlotSpace m)}

variable (T)

theorem PolynomialRows.pair_variation (j : Fin T.n) (p : ModeInput d) (k : V →ₗ[ℂ] ℂ)
    {x y : ℝ → SlotSpace m} {a b : SlotSpace m}
    (hx : ∀ i, HasDerivAt (fun t => x t i) (a i) 0)
    (hy : ∀ i, HasDerivAt (fun t => y t i) (b i) 0) :
    HasDerivAt (fun t => k (T.table.op j p (x t) (y t)))
      (k (T.table.op j p a (y 0) + T.table.op j p (x 0) b)) 0 := by
  rw [map_add]
  simp_rw [T.tested j,← Finset.sum_add_distrib]
  refine HasDerivAt.sum (fun i _ => HasDerivAt.sum fun r _ => ?_)
  exact (hx i).mul ((hy r).mul_const _)

theorem PolynomialRows.cartan_variation (j : Fin T.n) (k : V →ₗ[ℂ] ℂ)
    {L : ℝ → Module.End ℂ (SlotSpace m)} (e : ∀ x, L 0 x = x)
    (l : ∀ x i, HasDerivAt (fun t => L t x i) (Complex.I * K x i) 0)
    (x y : SlotSpace m) :
    HasDerivAt (fun t => k (T.table.op j (1,0) (L t x) (L t y)))
      (Complex.I * k (T.table.op j (1,0) (K x) y + T.table.op j (1,0) x (K y))) 0 := by
  have a := T.pair_variation j (1,0) k (x := fun t => L t x) (y := fun t => L t y)
    (a := Complex.I • K x) (b := Complex.I • K y) (l x) (l y)
  simpa only [e,map_smul,LinearMap.smul_apply,map_add,smul_eq_mul,mul_add] using a

#print axioms XuGap.PolynomialRows.pair_variation
#print axioms XuGap.PolynomialRows.cartan_variation

end XuGap
