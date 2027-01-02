import PhysicalBlocks.Gaussian

/-! The full coordinate projection, every principal domain and every shifted window of the original formula at the same chart center. -/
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

structure Estimates (N : ℕ) (u : E) (t D : ℝ) (τ : X → ℝ) (d : X → X → ℝ)
    (σ r M P T C B H : ℝ) (V : E → Matrix (X × Fin 3) (X × Fin 3) ℝ)
    (b : E → X × Fin 3 → ℝ) (O : NativeWindowRoster (X × Fin 3)) : Prop where
  decay : 0 < σ
  low : (actualSymCovariance (V u) O - (1/(2*M):ℝ) •
    (1 : Matrix (X × Fin 3) (X × Fin 3) ℝ)).PosSemidef
  high : (H • (1 : Matrix (X × Fin 3) (X × Fin 3) ℝ) -
    actualSymCovariance (V u) O).PosSemidef
  inverse : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (e : Y ↪ X) (v : ℝ), 0 ≤ v →
    MatrixBounds N u (factor M v*t) (N*D) (τ ∘ e) (fun i j => d (e i) (e j))
      (6*σ) (C*(factor M v*B)) (fun w => (shifted V (colors e) v w)⁻¹)
  column : ∀ v, 0 ≤ v → MatrixBounds N u (factor M v*t) (N*D) τ d (6*σ)
    (C*(factor M v*B)) (fun w => actualRtilde (V w) O v)
  defect : ∀ v, 0 ≤ v → MatrixBounds N u t (D+N*D) τ d (2*σ)
    (C*(factor M v*loss (3*σ) r (C*P) B)) (fun w => actualDefect (V w) O v)
  covariance : MatrixBounds N u t (N*D) τ d (6*σ) (C*B)
    (fun w => actualSymCovariance (V w) O)
  difference : MatrixBounds N u t (N*D+(D+N*D)) τ d (2*σ) (lossCost σ r P B C)
    (fun w => actualSymCovariance (V w) O - (V w)⁻¹)
  residual : MatrixBounds N u t (D+(N*D+(D+N*D))) τ d σ
    (C*(C*P*lossCost σ r P B C)) (fun w => V w * actualSymCovariance (V w) O - 1)
  mean : VectorBounds N u t (N*D+D) τ ((C*(C*B))*T) (WindowJets.center V O b)
  force : VectorBounds N u t (D+(N*D+(D+N*D))+D) τ ((C*(C*P*lossCost σ r P B C))*T)
    (fun w => V w *ᵥ WindowJets.center V O b w + b w)

include p q eq same in
theorem estimates : Estimates N u t D τ d σ r M P T C B H V b O := by
  refine ⟨q.decay,?_,?_,fun e _ hv => principal p q eq hv e,
    fun _ hv => column p q eq hv,fun _ hv => defect p q eq hv,covariance p q eq,
    difference p q eq,residual p q eq,mean p q eq same,force p q eq same⟩
  · rw [← eq.eq_of_nhds]
    exact q.low
  rw [← eq.eq_of_nhds]
  exact q.high

end
end XuGap.PhysicalBlocks
#print axioms XuGap.PhysicalBlocks.Estimates
#print axioms XuGap.PhysicalBlocks.estimates
