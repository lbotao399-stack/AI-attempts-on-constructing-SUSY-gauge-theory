import WeightedWindows.Locality

/-! Both directions of the normalized principal estimate keep the second denominator at positive order. The exterior error keeps one denominator at every order. -/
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

include s in
omit [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I] in
theorem Travel.restrict (e : I ↪ G) :
    Travel N (τ ∘ e) (Z.submatrix e e) :=
  ⟨fun _ => s.nn _,fun _ _ => s.one _ _,fun _ _ _ => s.move _ _ _⟩

include h pos hv l tr hc in
theorem principal_bounds (e : I ↪ G) :
    Both N u (factor M v*t) (N*D) (τ ∘ e) (fun i a => d (e i) (e a))
      (6*σ) (C*(factor M v*budget N ρ μ M P Q C))
      (fun w => (shifted U e v w)⁻¹) := by
  have fp := (factor_pos (h.floor.trans h.high) hv).le
  have b := ColumnWeights.restrict_bounds ((bounds h O l hc).scale fp) e
  have a : Control N u (factor M v*t) (N*D) (τ ∘ e) (fun i a => d (e i) (e a))
      (7*σ) (factor M v*budget N ρ μ M P Q C)
      (fun w => (shifted U e v w)⁻¹) :=
    ⟨_,b,principal h pos tr hv e⟩
  exact a.both (σ := σ) (tr.restrict e) (mul_nonneg fp h.pos.le)
    (mul_nonneg (Nat.cast_nonneg _) h.rate) hc
    (ColumnWeights.restrict_geometry h.geometry e) (by linarith)

include h pos hv l tr hc in
theorem shifted_columns :
    Both N u (factor M v*t) (N*D) τ d (6*σ)
      (C*(factor M v*budget N ρ μ M P Q C)) (fun w => actualRtilde (U w) O v) := by
  have fp := (factor_pos (h.floor.trans h.high) hv).le
  have a : Control N u (factor M v*t) (N*D) τ d (7*σ)
      (factor M v*budget N ρ μ M P Q C) (fun w => actualRtilde (U w) O v) :=
    ⟨_,(bounds h O l hc).scale fp,fun i a => column h pos tr hv O a i⟩
  exact a.both tr (mul_nonneg fp h.pos.le) (mul_nonneg (Nat.cast_nonneg _) h.rate)
    hc h.geometry (by linarith)

include h pos hv l tr hc in
theorem shifted_error :
    Both N u t (D+N*D) τ d (2*σ)
      (C*(factor M v*loss (3*σ) r (C*P) (budget N ρ μ M P Q C)))
      (fun w => actualDefect (U w) O v) := by
  have fp := (factor_pos (h.floor.trans h.high) hv).le
  have a : Control N u t (D+N*D) τ d (3*σ)
      (factor M v*loss (3*σ) r (C*P) (budget N ρ μ M P Q C))
      (fun w => actualDefect (U w) O v) :=
    ⟨_,(defect_bound h O l hc).scale fp,fun i a => defect h pos tr hv O a i⟩
  exact a.both tr h.pos.le (add_nonneg h.rate (mul_nonneg (Nat.cast_nonneg _) h.rate))
    hc h.geometry (by linarith)

end
end XuGap.WeightedWindows
#print axioms XuGap.WeightedWindows.Travel.restrict
#print axioms XuGap.WeightedWindows.principal_bounds
#print axioms XuGap.WeightedWindows.shifted_columns
#print axioms XuGap.WeightedWindows.shifted_error
