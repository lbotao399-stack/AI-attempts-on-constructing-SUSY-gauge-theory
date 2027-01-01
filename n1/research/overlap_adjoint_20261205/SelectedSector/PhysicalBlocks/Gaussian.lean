import PhysicalBlocks.Shifted

/-! The covariance uses the symmetrized windows. The mean and its residual retain the original transposed columns. -/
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
open ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open WindowJets (factor shifted loss)
open WeightedWindows (lossCost)
variable [Fintype X] [DecidableEq X] {Y : Type} [Fintype Y] [DecidableEq Y]
    {μ M B H C σ r v : ℝ} {L : Matrix (X × Fin 3) (X × Fin 3) ℝ}
    {O : NativeWindowRoster (X × Fin 3)}
    (p : Precision N u t D (fun z => τ z.1) (fun i j => d i.1 j.1) ρ μ M P T U a L)
    (q : WeightedWindows.Estimates N u t D (fun z => τ z.1) (fun i j => d i.1 j.1)
      σ r M P T C B H U a O)
    (eq : U =ᶠ[𝓝 u] V) (same : a =ᶠ[𝓝 u] b)

include p q eq in
theorem covariance :
    MatrixBounds N u t (N*D) τ d (6*σ) (C*B)
      (fun w => actualSymCovariance (V w) O) :=
  matrix_control q.covariance p.geometry p.pos.le
    (mul_nonneg (Nat.cast_nonneg _) p.rate) (fun x => zero_lt_one.trans_le (p.weight (x,0)))
    (eq.fun_comp (fun A => actualSymCovariance A O))

include p q eq in
theorem difference :
    MatrixBounds N u t (N*D+(D+N*D)) τ d (2*σ) (lossCost σ r P B C)
      (fun w => actualSymCovariance (V w) O - (V w)⁻¹) := by
  have hd := p.rate
  exact matrix_control q.difference p.geometry p.pos.le (by positivity)
    (fun x => zero_lt_one.trans_le (p.weight (x,0)))
    (eq.fun_comp (fun A => actualSymCovariance A O - A⁻¹))

include p q eq in
theorem residual :
    MatrixBounds N u t (D+(N*D+(D+N*D))) τ d σ
      (C*(C*P*lossCost σ r P B C)) (fun w => V w * actualSymCovariance (V w) O - 1) := by
  have hd := p.rate
  exact matrix_control q.residual p.geometry p.pos.le (by positivity)
    (fun x => zero_lt_one.trans_le (p.weight (x,0)))
    (eq.fun_comp (fun A => A * actualSymCovariance A O - 1))

include p q eq same in
theorem mean :
    VectorBounds N u t (N*D+D) τ ((C*(C*B))*T) (WindowJets.center V O b) := by
  refine (vector_control (τ := τ) q.mean
    (fun x => zero_lt_one.trans_le (p.weight (x,0)))).transfer ?_
  filter_upwards [eq,same] with w hw hx
  simp only [WindowJets.center,hw,hx]

include p q eq same in
theorem force :
    VectorBounds N u t (D+(N*D+(D+N*D))+D) τ ((C*(C*P*lossCost σ r P B C))*T)
      (fun w => V w *ᵥ WindowJets.center V O b w + b w) := by
  refine (vector_control (τ := τ) (a := fun w => U w *ᵥ WindowJets.center U O a w + a w)
    q.force (fun x => zero_lt_one.trans_le (p.weight (x,0)))).transfer ?_
  filter_upwards [eq,same] with w hw hx
  simp only [WindowJets.center,hw,hx]

end
end XuGap.PhysicalBlocks
#print axioms XuGap.PhysicalBlocks.covariance
#print axioms XuGap.PhysicalBlocks.difference
#print axioms XuGap.PhysicalBlocks.residual
#print axioms XuGap.PhysicalBlocks.mean
#print axioms XuGap.PhysicalBlocks.force
