import OrderedLinks.Support
import OrderedLinks.Selected

/-! Both orientations use the Euclidean color operator norm at the same output link. The force bound includes order zero. -/
namespace XuGap.OrderedLinks
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ColumnWeights (Precision)
open PhysicalBlocks (MatrixBounds VectorBounds block vector colors)
open WeightedWindows (Both)
open Filter Topology
open scoped Matrix.Norms.L2Operator ContDiff

variable {X : Type} [Fintype X] {m n N : ℕ}
    {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
    {η t D ρ B T : ℝ} {τ : X → ℝ} {d : X → X → ℝ}
    {U : (Fin n → ℝ) → Matrix (X × Fin 3) (X × Fin 3) ℝ}
    {Y : Config m → Matrix (X × Fin 3) (X × Fin 3) ℝ}
    {a : (Fin n → ℝ) → X × Fin 3 → ℝ} {b : Config m → X × Fin 3 → ℝ}

def MatrixEstimate (V : Config m) (t : ℝ) (h : Fin n → Link m → Fin 3 → ℝ)
    (η D : ℝ) (τ : X → ℝ) (d : X → X → ℝ) (ρ B : ℝ)
    (Y : Config m → Matrix (X × Fin 3) (X × Fin 3) ℝ) : Prop :=
  (∀ x y, regular t (block Y x y) h V) ∧
    (∀ x, (∑ y, Real.exp (ρ*d x y) * (‖block Y x y V‖ + ‖block Y y x V‖)) ≤ 3*(B+B)) ∧
    (1 ≤ n → ∀ x, ((τ x)^n)⁻¹ * (∑ y, Real.exp (ρ*d x y) *
      (‖successive t (block Y x y) h V‖ + ‖successive t (block Y y x) h V‖)) ≤
      3*(D^n*(η*(B+B))))

def VectorEstimate (V : Config m) (t : ℝ) (h : Fin n → Link m → Fin 3 → ℝ)
    (D : ℝ) (τ : X → ℝ) (T : ℝ) (b : Config m → X × Fin 3 → ℝ) : Prop :=
  ∀ x, regular t (vector b x) h V ∧
    ((τ x)^n)⁻¹ * ‖successive t (vector b x) h V‖ ≤ 3*(D^n*(t*T))

theorem matrix (le : n ≤ N) (hw : ∀ x, 0 ≤ τ x)
    (p : MatrixBounds N 0 η D τ d ρ B U)
    (c : ∀ i j, ContDiff ℝ N (fun y => U y i j))
    (e : U =ᶠ[𝓝 0] Y ∘ ordered (slots h) V t) :
    MatrixEstimate V t h η D τ d ρ B Y := by
  have a (x y : X) : regular t (block Y x y) h V ∧
      ‖successive t (block Y x y) h V‖ ≤ ‖iteratedFDeriv ℝ n (block U x y) 0‖ :=
    evaluate le (PhysicalBlocks.smooth x y (fun _ _ => c _ _))
      (e.fun_comp (fun A => A.submatrix (Prod.mk x) (Prod.mk y)))
  refine ⟨fun x y => (a x y).1,fun x => ?_,fun lo x => ?_⟩
  · have z : U 0 = Y V := by rw [e.eq_of_nhds,Function.comp_apply,center]
    simpa only [block,z] using (p x).1
  refine le_trans ?_ ((p x).2 n lo le)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_)
    (inv_nonneg.mpr (pow_nonneg (hw x) _))
  exact mul_le_mul_of_nonneg_left (add_le_add (a x y).2 (a y x).2) (Real.exp_nonneg _)

omit [Fintype X] in
theorem source (le : n ≤ N) (hw : ∀ x, 0 ≤ τ x)
    (p : VectorBounds N 0 t D τ T a)
    (c : ∀ i, ContDiff ℝ N (fun y => a y i))
    (e : a =ᶠ[𝓝 0] b ∘ ordered (slots h) V t) :
    VectorEstimate V t h D τ T b := by
  intro x
  have u : regular t (vector b x) h V ∧
      ‖successive t (vector b x) h V‖ ≤ ‖iteratedFDeriv ℝ n (vector a x) 0‖ :=
    evaluate le (PhysicalBlocks.smooth_vector x (fun _ => c _))
      (e.fun_comp (fun z => WithLp.toLp 2 (fun i => z (x,i))))
  exact ⟨u.1,(mul_le_mul_of_nonneg_left u.2 (inv_nonneg.mpr (pow_nonneg (hw x) _))).trans
    (p x n le)⟩

end
end XuGap.OrderedLinks
#print axioms XuGap.OrderedLinks.MatrixEstimate
#print axioms XuGap.OrderedLinks.VectorEstimate
#print axioms XuGap.OrderedLinks.matrix
#print axioms XuGap.OrderedLinks.source
