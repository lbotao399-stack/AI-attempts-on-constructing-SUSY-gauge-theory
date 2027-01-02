import WeightedWindows.Mean

/-! Keep the undifferentiated spectral test independent of the cost of relocating jets. Compress the covariance only after taking the full symmetric part. -/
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

include h pos in
theorem ground : ∃ R, Family 0 u t 0 d ρ μ M M U R := by
  obtain ⟨A,b,c⟩ := h.center
  have hm := h.floor.trans h.high
  exact ⟨A,⟨⟨h.geometry,h.decay,h.floor,h.high,hm.le⟩,pos,h.lower,h.upper,
    h.pos.le,h.small,le_rfl,b,fun i a =>
    base ((h.matrix i a).1.plain.1.of_le (by simp)) (c i a)⟩⟩

variable (O : NativeWindowRoster G)
    (locality : Locality O d ρ μ M M β r Q)
    (ok : discrepancy β r M (mass ρ μ M M Q) ≤ 1/(2*M))

include h pos locality ok in
theorem floor :
    (actualSymCovariance (U u) O - (1/(2*M):ℝ) • (1 : Matrix G G ℝ)).PosSemidef ∧
    (WindowJets.ceiling β r M (mass ρ μ M M Q) • (1 : Matrix G G ℝ) -
      actualSymCovariance (U u) O).PosSemidef := by
  obtain ⟨_,a⟩ := ground h pos
  exact a.floor O locality ok

omit [Fintype I] in
include h pos locality ok in
theorem restricted (e : I ↪ G) :
    let Y := actualWindow (actualSymCovariance (U u) O) e
    Y.PosDef ∧ (Y - (1/(2*M):ℝ) • (1 : Matrix I I ℝ)).PosSemidef ∧
      (WindowJets.ceiling β r M (mass ρ μ M M Q) • (1 : Matrix I I ℝ) - Y).PosSemidef := by
  obtain ⟨_,a⟩ := ground h pos
  exact a.restrict O locality e ok

end
end XuGap.WeightedWindows
#print axioms XuGap.WeightedWindows.ground
#print axioms XuGap.WeightedWindows.floor
#print axioms XuGap.WeightedWindows.restricted
