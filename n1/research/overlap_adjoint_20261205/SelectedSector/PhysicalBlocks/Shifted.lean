import PhysicalBlocks.Domain

/-! All nonnegative shifts and every principal link injection use the same two endpoint bounds, now on the original input. -/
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

variable (hv : 0 ≤ v)

include p q eq hv in
theorem principal (e : Y ↪ X) :
    MatrixBounds N u (factor M v*t) (N*D) (τ ∘ e) (fun i j => d (e i) (e j))
      (6*σ) (C*(factor M v*B)) (fun w => (shifted V (colors e) v w)⁻¹) := by
  have fp := WindowJets.factor_pos (p.floor.trans p.high) hv
  refine matrix_control (τ := τ ∘ e) (d := fun i j => d (e i) (e j))
    (q.principal (colors e) v hv) (ColumnWeights.restrict_geometry p.geometry (colors e))
    (mul_nonneg fp.le p.pos.le) (mul_nonneg (Nat.cast_nonneg _) p.rate)
    (fun x => zero_lt_one.trans_le (p.weight (e x,0))) ?_
  filter_upwards [eq] with w hw
  simp only [shifted,hw]

include p q eq hv in
theorem column :
    MatrixBounds N u (factor M v*t) (N*D) τ d (6*σ)
      (C*(factor M v*B)) (fun w => actualRtilde (V w) O v) := by
  have fp := WindowJets.factor_pos (p.floor.trans p.high) hv
  exact matrix_control (q.column v hv) p.geometry (mul_nonneg fp.le p.pos.le)
    (mul_nonneg (Nat.cast_nonneg _) p.rate)
    (fun x => zero_lt_one.trans_le (p.weight (x,0))) (eq.fun_comp (fun A => actualRtilde A O v))

include p q eq hv in
theorem defect :
    MatrixBounds N u t (D+N*D) τ d (2*σ) (C*(factor M v*loss (3*σ) r (C*P) B))
      (fun w => actualDefect (V w) O v) := by
  exact matrix_control (q.error v hv) p.geometry p.pos.le
    (add_nonneg p.rate (mul_nonneg (Nat.cast_nonneg _) p.rate))
    (fun x => zero_lt_one.trans_le (p.weight (x,0))) (eq.fun_comp (fun A => actualDefect A O v))

end
end XuGap.PhysicalBlocks
#print axioms XuGap.PhysicalBlocks.principal
#print axioms XuGap.PhysicalBlocks.column
#print axioms XuGap.PhysicalBlocks.defect
