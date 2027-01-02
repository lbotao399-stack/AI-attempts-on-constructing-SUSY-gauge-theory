import WeightedWindows.Shifted

/-! The unsymmetrized difference is the full inverse times the actual column defect. Transposition gives the distinct error acting on the mean. -/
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

def lossCost (σ r P B C : ℝ) := C*(C*B*loss (3*σ) r (C*P) B)

include h pos l tr hc in
theorem difference_control :
    Both N u t (N*D+(D+N*D)) τ d (2*σ) (lossCost σ r P (budget N ρ μ M P Q C) C)
      (fun w => actualRtilde (U w) O 0 - (U w)⁻¹) := by
  have hd := h.rate
  have a := (full h pos O l tr hc).mul (error_control h pos O l tr hc) tr h.pos.le
    (by positivity) hc h.geometry (by linarith [l.pos]) (by linarith [l.pos])
  simp only [← actualWindowErrorIdentity _ (pos _) O]
  exact a.both tr h.pos.le (by positivity) hc h.geometry (by linarith)

include h pos l tr hc in
theorem reverse_error :
    Both N u t (N*D+(D+N*D)) τ d (2*σ) (lossCost σ r P (budget N ρ μ M P Q C) C)
      (fun w => (actualRtilde (U w) O 0)ᵀ - (U w)⁻¹) := by
  have a (w : E) : ((U w)⁻¹)ᵀ = (U w)⁻¹ := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using (pos w).inv.1
  simpa only [Matrix.transpose_sub,a] using (difference_control h pos O l tr hc).flip h.geometry

include h pos l tr hc in
theorem columns :
    Both N u t (N*D) τ d (6*σ) (C*budget N ρ μ M P Q C)
      (fun w => actualRtilde (U w) O 0) :=
  (window h pos O l tr hc).both tr h.pos.le
    (mul_nonneg (Nat.cast_nonneg _) h.rate) hc h.geometry (by linarith)

include h pos l tr hc in
theorem covariance :
    Both N u t (N*D) τ d (6*σ) (C*budget N ρ μ M P Q C)
      (fun w => actualSymCovariance (U w) O) :=
  (columns h pos O l tr hc).sym h.pos.le h.geometry

include h pos l tr hc in
theorem covariance_error :
    Both N u t (N*D+(D+N*D)) τ d (2*σ) (lossCost σ r P (budget N ρ μ M P Q C) C)
      (fun w => actualSymCovariance (U w) O - (U w)⁻¹) := by
  have a := (difference_control h pos O l tr hc).sym h.pos.le h.geometry
  simp only [actualSymErrorIdentity _ (pos _) O]
  simpa only [← actualWindowErrorIdentity _ (pos _) O] using a

end
end XuGap.WeightedWindows
#print axioms XuGap.WeightedWindows.lossCost
#print axioms XuGap.WeightedWindows.difference_control
#print axioms XuGap.WeightedWindows.reverse_error
#print axioms XuGap.WeightedWindows.columns
#print axioms XuGap.WeightedWindows.covariance
#print axioms XuGap.WeightedWindows.covariance_error
