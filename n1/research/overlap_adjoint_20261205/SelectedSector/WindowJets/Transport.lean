import WindowJets.Residual

/-! A column acting on an affine source retains the scale of the source at order zero and at each mixed derivative. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open Matrix ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualResolventExponential851 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open ActualPhysicalWindowDecay851 ActualRowColQuadratic851
variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    {d : G → G → ℝ} {ρ σ m M P Q B : ℝ} {A R : Matrix G G ℝ}
open scoped ContDiff
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {t D : ℝ} {f g : E → ℝ}

variable {U : E → Matrix G G ℝ} {L : Matrix G G ℝ}


open WickJets

variable (z : E → G → ℝ)

omit [DecidableEq G] in
theorem Control.vector (p : Control K u t D d σ P U) (g : Geometry d) (hs : 0 ≤ σ)
    (hd : 0 ≤ D) (hb : 0 ≤ B) (hq : 0 ≤ Q) (ht : 0 ≤ t)
    (s : ∀ i, priced K u B (t*Q) (fun w => z w i)) (i : G) :
    priced K u (D+B) (t*(P*Q)) (fun w => (U w *ᵥ z w) i) := by
  obtain ⟨A,a,e⟩ := p
  have v (j : G) : priced K u (D+B) (t*(A i j*Q)) (fun w => U w i j * z w j) := by
    rw [mul_left_comm]
    exact KernelJets.multiply (e i j).plain (s j)
  refine finite _ v ht (add_nonneg hd hb) (fun _ => mul_nonneg (a.nn _ _) hq) ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (a.rows g hs i) hq

theorem negative (p : priced K u D P f) : priced K u D P (fun w => -f w) := by
  simpa only [one_mul,neg_one_mul] using KernelJets.by_const (a := (-1 : ℝ))
    (B := 1) (by norm_num) p

variable (O : NativeWindowRoster G)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
def center (U : E → Matrix G G ℝ) (O : NativeWindowRoster G) (z : E → G → ℝ)
    (w : E) : G → ℝ := -((actualRtilde (U w) O 0)ᵀ *ᵥ z w)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mean_eq (p : A.PosDef) (v : G → ℝ) :
    A *ᵥ (-((actualRtilde A O 0)ᵀ *ᵥ v)) + v =
      -((A * ((actualRtilde A O 0)ᵀ - A⁻¹)) *ᵥ v) := by
  rw [Matrix.mul_sub,inverse_right p,Matrix.sub_mulVec,Matrix.one_mulVec,
    Matrix.mulVec_neg,Matrix.mulVec_mulVec,neg_sub]
  abel

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.Control.vector
#print axioms XuGap.WindowJets.negative
#print axioms XuGap.WindowJets.center
#print axioms XuGap.WindowJets.mean_eq
