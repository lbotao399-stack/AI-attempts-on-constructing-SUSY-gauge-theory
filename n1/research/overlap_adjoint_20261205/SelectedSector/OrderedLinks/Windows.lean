import OrderedLinks.Interval

/-! Actual successive derivatives of the shifted principal inverses, assembled columns, exterior error, symmetric covariance, transposed mean and both residuals. -/
namespace XuGap.OrderedLinks
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ColumnWeights (Precision)
open PhysicalBlocks (MatrixBounds VectorBounds block vector colors)
open WeightedWindows (Both)
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator ContDiff

variable {X : Type} [Fintype X] {m n N : ℕ}
    {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
    {η t D ρ B T : ℝ} {τ : X → ℝ} {d : X → X → ℝ}
    {U : (Fin n → ℝ) → Matrix (X × Fin 3) (X × Fin 3) ℝ}
    {Y : Config m → Matrix (X × Fin 3) (X × Fin 3) ℝ}
    {a : (Fin n → ℝ) → X × Fin 3 → ℝ} {b : Config m → X × Fin 3 → ℝ}

open ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open WindowJets (factor shifted loss)
open WeightedWindows (lossCost)
variable [DecidableEq X] {I : Type} [Fintype I] [DecidableEq I]
    {μ M P H C σ r v : ℝ} {L : Matrix (X × Fin 3) (X × Fin 3) ℝ}
    {O : NativeWindowRoster (X × Fin 3)}
    (p : Precision N 0 t D (fun z => τ z.1) (fun i j => d i.1 j.1) ρ μ M P T U a L)
    (q : WeightedWindows.Estimates N 0 t D (fun z => τ z.1) (fun i j => d i.1 j.1)
      σ r M P T C B H U a O)
    (e : U =ᶠ[𝓝 0] Y ∘ ordered (slots h) V t)
    (g : a =ᶠ[𝓝 0] b ∘ ordered (slots h) V t) (le : n ≤ N)

structure Estimates (N : ℕ) (V : Config m) (t : ℝ) (h : Fin n → Link m → Fin 3 → ℝ)
    (D : ℝ) (τ : X → ℝ) (d : X → X → ℝ)
    (σ r M P T C B H : ℝ) (Y : Config m → Matrix (X × Fin 3) (X × Fin 3) ℝ)
    (b : Config m → X × Fin 3 → ℝ) (O : NativeWindowRoster (X × Fin 3)) : Prop where
  decay : 0 < σ
  low : (actualSymCovariance (Y V) O - (1/(2*M):ℝ) •
    (1 : Matrix (X × Fin 3) (X × Fin 3) ℝ)).PosSemidef
  high : (H • (1 : Matrix (X × Fin 3) (X × Fin 3) ℝ) -
    actualSymCovariance (Y V) O).PosSemidef
  inverse : ∀ {I : Type} [Fintype I] [DecidableEq I] (e : I ↪ X) (v : ℝ), 0 ≤ v →
    MatrixEstimate V t h (factor M v*t) (N*D) (τ ∘ e) (fun i j => d (e i) (e j))
      (6*σ) (C*(factor M v*B)) (fun w => (shifted Y (colors e) v w)⁻¹)
  column : ∀ v, 0 ≤ v → MatrixEstimate V t h (factor M v*t) (N*D) τ d (6*σ)
    (C*(factor M v*B)) (fun w => actualRtilde (Y w) O v)
  defect : ∀ v, 0 ≤ v → MatrixEstimate V t h t (D+N*D) τ d (2*σ)
    (C*(factor M v*loss (3*σ) r (C*P) B)) (fun w => actualDefect (Y w) O v)
  covariance : MatrixEstimate V t h t (N*D) τ d (6*σ) (C*B)
    (fun w => actualSymCovariance (Y w) O)
  difference : MatrixEstimate V t h t (N*D+(D+N*D)) τ d (2*σ) (lossCost σ r P B C)
    (fun w => actualSymCovariance (Y w) O - (Y w)⁻¹)
  residual : MatrixEstimate V t h t (D+(N*D+(D+N*D))) τ d σ
    (C*(C*P*lossCost σ r P B C)) (fun w => Y w * actualSymCovariance (Y w) O - 1)
  mean : VectorEstimate V t h (N*D+D) τ ((C*(C*B))*T) (WindowJets.center Y O b)
  force : VectorEstimate V t h (D+(N*D+(D+N*D))+D) τ ((C*(C*P*lossCost σ r P B C))*T)
    (fun w => Y w *ᵥ WindowJets.center Y O b w + b w)

include p q e g le in
theorem estimates : Estimates N V t h D τ d σ r M P T C B H Y b O := by
  have hw (x : X) : 0 < τ x := zero_lt_one.trans_le (p.weight (x,0))
  have z : U 0 = Y V := by rw [e.eq_of_nhds,Function.comp_apply,center]
  have hd := p.rate
  have fp (v : ℝ) (hv : 0 ≤ v) := mul_nonneg
    (WindowJets.factor_pos (p.floor.trans p.high) hv).le p.pos.le
  refine ⟨q.decay,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← z]
    exact q.low
  · rw [← z]
    exact q.high
  · intro I _ _ f v hv
    refine from_both ?_ le (fun i => hw (f i)) (by positivity) (fp v hv)
      (ColumnWeights.restrict_geometry p.geometry (colors f)) (q.principal (colors f) v hv)
    filter_upwards [e] with w ew
    simp only [shifted,Function.comp_apply] at ew ⊢
    rw [ew]
  · intro v hv
    exact from_both (e.fun_comp (fun A => actualRtilde A O v)) le hw
      (by positivity) (fp v hv) p.geometry (q.column v hv)
  · intro v hv
    exact from_both (e.fun_comp (fun A => actualDefect A O v)) le hw
      (by positivity) p.pos.le p.geometry (q.error v hv)
  · exact from_both (e.fun_comp (fun A => actualSymCovariance A O)) le hw
      (by positivity) p.pos.le p.geometry q.covariance
  · exact from_both (e.fun_comp (fun A => actualSymCovariance A O - A⁻¹)) le hw
      (by positivity) p.pos.le p.geometry q.difference
  · exact from_both (e.fun_comp (fun A => A * actualSymCovariance A O - 1)) le hw
      (by positivity) p.pos.le p.geometry q.residual
  · refine from_priced (a := WindowJets.center U O a) ?_ le hw q.mean
    filter_upwards [e,g] with w ew gw
    simp only [WindowJets.center,Function.comp_apply] at ew gw ⊢
    rw [ew,gw]
  refine from_priced (a := fun w => U w *ᵥ WindowJets.center U O a w + a w) ?_ le hw q.force
  filter_upwards [e,g] with w ew gw
  simp only [WindowJets.center,Function.comp_apply] at ew gw ⊢
  rw [ew,gw]

end
end XuGap.OrderedLinks
#print axioms XuGap.OrderedLinks.Estimates
#print axioms XuGap.OrderedLinks.estimates
