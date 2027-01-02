import WindowLog.Scalar

/-! Use the positive real spectrum. Relate the spectral logarithm to the actual determinant and the diagonal resolvent, without integrating two divergent terms separately. -/
namespace XuGap.WindowLog
noncomputable section
open scoped BigOperators

open ActualPrincipalGramSpectral851 ActualPhysicalWindowResidual851
open Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C H U V : Matrix G G ℝ} {O : NativeWindowRoster G}
    {M a b q u : ℝ}

def reading (h : A.IsHermitian) (f : ℝ → ℝ) :=
  Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary (diagonal (fun i => f (h.eigenvalues i)))

theorem reading_const (h : A.IsHermitian) (c : ℝ) :
    reading h (fun _ => c) = c • (1 : Matrix G G ℝ) := by
  have e : (diagonal (fun _ : G => c)) = c • (1 : Matrix G G ℝ) := by
    rw [← diagonal_one,← diagonal_smul]
    congr 1
    funext i
    exact (mul_one c).symm
  rw [reading,e,map_smul,map_one]

theorem reading_add (h : A.IsHermitian) (f g : ℝ → ℝ) :
    reading h (fun x => f x + g x) = reading h f + reading h g := by
  rw [reading,reading,reading,← map_add,diagonal_add]

theorem reading_sub (h : A.IsHermitian) (f g : ℝ → ℝ) :
    reading h (fun x => f x - g x) = reading h f - reading h g := by
  rw [reading,reading,reading,← map_sub,diagonal_sub]

theorem reading_mul (h : A.IsHermitian) (f g : ℝ → ℝ) :
    reading h f * reading h g = reading h (fun x => f x * g x) := by
  rw [reading,reading,reading,← map_mul,diagonal_mul_diagonal]

theorem reading_shift (h : A.IsHermitian) (v : ℝ) :
    reading h (fun x => x+v) = A + v • (1 : Matrix G G ℝ) := by
  rw [reading_add h (fun x => x) (fun _ => v),reading_const]
  exact congrArg (fun Z => Z + v • (1 : Matrix G G ℝ)) (spectral h).symm

theorem reading_inverse (p : A.PosDef) (hu : 0 ≤ u) :
    (A + u • (1 : Matrix G G ℝ))⁻¹ = reading p.1 (fun x => (x+u)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [← reading_shift p.1 u,reading_mul,reading]
  have e (i : G) := mul_inv_cancel₀ (add_pos_of_pos_of_nonneg (p.eigenvalues_pos i) hu).ne'
  simp only [e,diagonal_one,map_one]

theorem reading_difference (p : A.PosDef) (hu : 0 ≤ u) :
    (1+u)⁻¹ • (1 : Matrix G G ℝ) - (A+u • (1 : Matrix G G ℝ))⁻¹ =
      reading p.1 (fun x => scalar x u) := by
  rw [reading_inverse p hu,← reading_const p.1,← reading_sub]
  rfl

theorem log_det (p : A.PosDef) : trace (reading p.1 Real.log) = Real.log A.det := by
  have e : A.det = ∏ i, p.1.eigenvalues i := by
    simpa only [RCLike.ofReal_real_eq_id,id_eq] using p.1.det_eq_prod_eigenvalues
  rw [reading,Unitary.conjStarAlgAut_apply,trace_mul_cycle,Unitary.coe_star_mul_self,
    one_mul,trace_diagonal,e,Real.log_prod (fun i _ => (p.eigenvalues_pos i).ne')]

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.reading
#print axioms XuGap.WindowLog.reading_const
#print axioms XuGap.WindowLog.reading_add
#print axioms XuGap.WindowLog.reading_sub
#print axioms XuGap.WindowLog.reading_mul
#print axioms XuGap.WindowLog.reading_shift
#print axioms XuGap.WindowLog.reading_inverse
#print axioms XuGap.WindowLog.reading_difference
#print axioms XuGap.WindowLog.log_det
