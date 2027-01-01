import WeightedWindows.Floor

/-! Fixed-chart content of (10.18)–(10.23). All shifts, principal domains, means and errors refer to one matrix and one window roster. -/
namespace XuGap.WeightedWindows
noncomputable section
open scoped BigOperators

open WindowJets WickJets Matrix
open ColumnWeights (Endpoints Precision)
open scoped ContDiff
open Filter Topology

variable {G I : Type} {τ : G → ℝ} {Z A R L : Matrix G G ℝ}
    {K N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {t D B P Q : ℝ} {f g : E → ℝ}

open ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualResolventExponential851 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open ActualPhysicalWindowDecay851 ActualRowColQuadratic851
variable [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    {U : E → Matrix G G ℝ} {j : E → G → ℝ} {d : G → G → ℝ}
    {ρ σ β μ M T v r C : ℝ}
    (h : Precision N u t D τ d ρ μ M P T U j L)
    (pos : ∀ w, (U w).PosDef)
    (s : Travel N τ Z) (hv : 0 ≤ v)
variable (O : NativeWindowRoster G)
    (l : Locality O d ρ μ M P (4*σ) r Q)
    (tr : Travel N τ (toll d σ C)) (hc : 0 ≤ C)

structure Estimates (N : ℕ) (u : E) (t D : ℝ) (τ : G → ℝ) (d : G → G → ℝ)
    (σ r M P T C B H : ℝ) (U : E → Matrix G G ℝ) (j : E → G → ℝ)
    (O : NativeWindowRoster G) : Prop where
  decay : 0 < σ
  low : (actualSymCovariance (U u) O - (1/(2*M):ℝ) • (1 : Matrix G G ℝ)).PosSemidef
  high : (H • (1 : Matrix G G ℝ) - actualSymCovariance (U u) O).PosSemidef
  principal : ∀ {I : Type} [Fintype I] [DecidableEq I] (e : I ↪ G) (v : ℝ), 0 ≤ v →
    Both N u (factor M v*t) (N*D) (τ ∘ e) (fun i a => d (e i) (e a))
      (6*σ) (C*(factor M v*B)) (fun w => (shifted U e v w)⁻¹)
  column : ∀ v, 0 ≤ v → Both N u (factor M v*t) (N*D) τ d (6*σ)
    (C*(factor M v*B)) (fun w => actualRtilde (U w) O v)
  error : ∀ v, 0 ≤ v → Both N u t (D+N*D) τ d (2*σ)
    (C*(factor M v*loss (3*σ) r (C*P) B)) (fun w => actualDefect (U w) O v)
  covariance : Both N u t (N*D) τ d (6*σ) (C*B)
    (fun w => actualSymCovariance (U w) O)
  difference : Both N u t (N*D+(D+N*D)) τ d (2*σ) (lossCost σ r P B C)
    (fun w => actualSymCovariance (U w) O - (U w)⁻¹)
  residual : Both N u t (D+(N*D+(D+N*D))) τ d σ
    (C*(C*P*lossCost σ r P B C)) (fun w => U w * actualSymCovariance (U w) O - 1)
  mean : ∀ i, priced N u ((N*D+D)*τ i) (t*((C*(C*B))*T))
    (fun w => WindowJets.center U O j w i)
  force : ∀ i, priced N u ((D+(N*D+(D+N*D))+D)*τ i)
    (t*((C*(C*P*lossCost σ r P B C))*T))
    (fun w => (U w *ᵥ WindowJets.center U O j w + j w) i)

variable {S : ℝ} (z : Locality O d ρ μ M M β r S)
    (ok : discrepancy β r M (mass ρ μ M M S) ≤ 1/(2*M))

include h pos l tr hc z ok in
theorem estimates :
    Estimates N u t D τ d σ r M P T C (budget N ρ μ M P Q C)
      (WindowJets.ceiling β r M (mass ρ μ M M S)) U j O := by
  have b := floor h pos O z ok
  exact ⟨by linarith [l.pos],b.1,b.2,fun e _ hv => principal_bounds h pos hv O l tr hc e,
    fun _ hv => shifted_columns h pos hv O l tr hc,fun _ hv => shifted_error h pos hv O l tr hc,
    covariance h pos O l tr hc,covariance_error h pos O l tr hc,residual h pos O l tr hc,
    mean h pos O l tr hc,mean_residual h pos O l tr hc⟩

end
end XuGap.WeightedWindows
#print axioms XuGap.WeightedWindows.Estimates
#print axioms XuGap.WeightedWindows.estimates
