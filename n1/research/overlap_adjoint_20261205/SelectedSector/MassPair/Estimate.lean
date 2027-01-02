import MassPair.Filtered

/-! For a contraction the loss of squared determinant lies between zero and the trace of its Gram defect. -/
namespace XuGap.MassPair
noncomputable section
open scoped BigOperators

section
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open ActualU1MatrixSpectralU01 (trace_eigenvalues)
open ActualU1PolarityConvergenceU01 (eigen_abs_le_norm)
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℂ)

theorem contraction (e : star A*A = 1 - star B*B) : ‖A‖ ≤ 1 := by
  have p : Matrix.PosSemidef (star A*A) := Matrix.posSemidef_conjTranspose_mul_self A
  have q : Matrix.PosSemidef (1-star A*A) := by
    rw [e,sub_sub_cancel]
    exact Matrix.posSemidef_conjTranspose_mul_self B
  have c : ‖star A*A‖ ≤ 1 := by
    apply ActualU1MatrixSpectralU01.hermitian_norm_le _ p.1 1 zero_le_one
    intro i
    have h := q.re_dotProduct_nonneg (p.1.eigenvectorBasis i)
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,map_sub,
      ← p.1.eigenvalues_eq,dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K,p.1.eigenvectorBasis.orthonormal.1 i] at h
    change 0 ≤ Complex.re (((1 : ℝ):ℂ)^2) - _ at h
    rw [Complex.ofReal_one,one_pow,Complex.one_re] at h
    rwa [abs_of_nonneg (p.eigenvalues_nonneg i),← sub_nonneg]
  rw [CStarRing.norm_star_mul_self] at c
  nlinarith

omit [Fintype ι] [Nonempty ι] in
theorem loss (s : Finset ι) (f : ι → ℝ) (h : ∀ i, f i ∈ Set.Icc 0 1) :
    1 - (∏ i ∈ s, f i) ≤ ∑ i ∈ s, (1-f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s d ih =>
    rw [Finset.prod_insert d,Finset.sum_insert d]
    have u := Finset.prod_le_one (s:=s) (f:=f) (fun j _ => (h j).1) (fun j _ => (h j).2)
    nlinarith [mul_nonneg (sub_nonneg.mpr (h i).2) (sub_nonneg.mpr u)]

theorem trace_bound (a : ‖A‖ ≤ 1) :
    0 ≤ 1 - (star A*A).det.re ∧
      1 - (star A*A).det.re ≤ (Matrix.trace (1-star A*A)).re := by
  have p : Matrix.PosSemidef (star A*A) := Matrix.posSemidef_conjTranspose_mul_self A
  let f := p.1.eigenvalues
  have h (i : ι) : f i ∈ Set.Icc 0 1 := by
    refine ⟨p.eigenvalues_nonneg i,?_⟩
    refine (le_abs_self _).trans ((eigen_abs_le_norm _ p.1 i).trans ?_)
    rw [CStarRing.norm_star_mul_self]
    exact mul_le_one₀ a (norm_nonneg _) a
  have d : (star A*A).det.re = ∏ i, f i := by
    rw [p.1.det_eq_prod_eigenvalues]
    change (∏ i, (f i:ℂ)).re = _
    rw [← Complex.ofReal_prod,Complex.ofReal_re]
  rw [d,Matrix.trace_sub,Complex.sub_re,trace_eigenvalues _ p.1]
  refine ⟨sub_nonneg.mpr (Finset.prod_le_one (fun i _ => (h i).1) (fun i _ => (h i).2)),?_⟩
  simpa [Finset.sum_sub_distrib,f] using loss Finset.univ f h

end

/-! The scalar error is bounded by the trace of the squared defect for all fields on the support, including singular massless matrices. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open ActualU2PfaffianBinomial ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
variable (v : ℝ) (hv : 0 < v) (h : v ≤ 1) (twice : v^2 = 2*m^2)
local notation "N" => massive U v
local notation "K" => green U m
local notation "X" => deficit U m
local notation "G" => filtered U m v

include g hm u twice

theorem reduced : ‖G‖ ≤ 1 := by
  refine contraction G X ?_
  rw [symmetric,← pow_two]
  exact fourth β U g m hm u v twice

theorem error :
    0 ≤ 1 - (star G * G).det.re ∧
      1 - (star G * G).det.re ≤ (Matrix.trace (X^2)).re := by
  have a := trace_bound G (reduced β U g m hm u v twice)
  rwa [show (1-star G*G) = X^2 by rw [fourth β U g m hm u v twice,sub_sub_cancel]] at a

end

end
end XuGap.MassPair
#print axioms XuGap.MassPair.contraction
#print axioms XuGap.MassPair.loss
#print axioms XuGap.MassPair.trace_bound
#print axioms XuGap.MassPair.reduced
#print axioms XuGap.MassPair.error
