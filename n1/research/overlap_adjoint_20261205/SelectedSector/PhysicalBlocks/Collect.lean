import PhysicalBlocks.Block

/-! Each fixed initial color contributes one full scalar row and column. Summing three such inequalities counts every terminal color exactly once. -/
namespace XuGap.PhysicalBlocks
noncomputable section
open scoped BigOperators

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator ContDiff
open ColumnWeights (Precision Endpoints)
open WeightedWindows (Both)
open WindowJets (Bounds Geometry)
open WickJets (priced)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} {u : E} {k N : ℕ} {t D ρ P T : ℝ}
    {τ : X → ℝ} {d : X → X → ℝ}
    {U V : E → Matrix (X × Fin 3) (X × Fin 3) ℝ}
    {a b : E → X × Fin 3 → ℝ}

variable [Fintype X]

theorem collect {f : X × Fin 3 → X × Fin 3 → ℝ} {F : X → X → ℝ} {B : ℝ}
    (h : ∀ x y, F x y ≤ ∑ i, ∑ j, f (x,i) (y,j)) (x : X)
    (p : ∀ i, ∑ z : X × Fin 3, Real.exp (ρ*d x z.1) *
      (f (x,i) z + f z (x,i)) ≤ B) :
    ∑ y, Real.exp (ρ*d x y) * (F x y + F y x) ≤ 3*B := by
  have b (y : X) : F x y + F y x ≤ ∑ i, ∑ j, (f (x,i) (y,j) + f (y,j) (x,i)) := by
    refine (add_le_add (h x y) (h y x)).trans_eq ?_
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => f (y,i) (x,j))]
  refine (Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (b y)
    (Real.exp_nonneg (ρ*d x y)))).trans ?_
  have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ => p i)
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at a
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simpa only [Finset.mul_sum] using a

omit [Fintype X] in
theorem collect_vector (x : X) (p : ∀ i, priced N u D (t*T) (fun w => a w (x,i)))
    (hk : k ≤ N) :
    ‖iteratedFDeriv ℝ k (vector a x) u‖ ≤ 3*(D^k*(t*T)) := by
  refine (vector_bound x hk (smooth_vector x fun i => (p i).1)).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (p i).2 k hk)

end
end XuGap.PhysicalBlocks
#print axioms XuGap.PhysicalBlocks.collect
#print axioms XuGap.PhysicalBlocks.collect_vector
