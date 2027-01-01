import WeightedWindows.Compare

/-! The original force is applied after transposing the columns. Both the mean and the residual carry t also at order zero. -/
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

include h in
theorem gram : Control N u t D τ d ρ P U :=
  ⟨_,h.price,fun i a => (h.matrix i a).1⟩

include h pos l tr hc in
theorem residual :
    Both N u t (D+(N*D+(D+N*D))) τ d σ
      (C*(C*P*lossCost σ r P (budget N ρ μ M P Q C) C))
      (fun w => U w * actualSymCovariance (U w) O - 1) := by
  have hd := h.rate
  have a := (gram h).mul (covariance_error h pos O l tr hc).left tr h.pos.le
    (by positivity) hc h.geometry (by linarith [l.pos]) (by linarith [l.pos,l.small])
  have b := a.both (β := σ) tr h.pos.le (by positivity) hc h.geometry (by linarith)
  simpa only [Matrix.mul_sub,inverse_right (pos _)] using b

include h pos l tr hc in
theorem mean (i : G) :
    priced N u ((N*D+D)*τ i) (t*((C*(C*budget N ρ μ M P Q C))*T))
      (fun w => WindowJets.center U O j w i) := by
  have b := ((columns h pos O l tr hc).flip h.geometry).left
  exact negative (b.vector j tr h.geometry (by linarith [l.pos])
    (mul_nonneg (Nat.cast_nonneg _) h.rate) h.rate h.constant hc h.pos.le h.force i)

include h pos l tr hc in
theorem mean_residual (i : G) :
    priced N u ((D+(N*D+(D+N*D))+D)*τ i)
      (t*((C*(C*P*lossCost σ r P (budget N ρ μ M P Q C) C))*T))
      (fun w => (U w *ᵥ WindowJets.center U O j w + j w) i) := by
  have hd := h.rate
  have a := (gram h).mul (reverse_error h pos O l tr hc).left tr h.pos.le
    (by positivity) hc h.geometry (by linarith [l.pos]) (by linarith [l.pos,l.small])
  simp only [WindowJets.center,mean_eq O (pos _)]
  exact negative (a.vector j tr h.geometry (by linarith [l.pos])
    (by positivity) h.rate h.constant hc h.pos.le h.force i)

end
end XuGap.WeightedWindows
#print axioms XuGap.WeightedWindows.gram
#print axioms XuGap.WeightedWindows.residual
#print axioms XuGap.WeightedWindows.mean
#print axioms XuGap.WeightedWindows.mean_residual
