import WeightedWindows.Defect

/-! The original shell estimate pays for the inverse and every window simultaneously. Shed one part for relocation, then split the exterior exponential between radius and separation. -/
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

include h l hc in
theorem bounds :
    Bounds d (7*σ) (price N d ρ μ M P (toll d σ C) L) (budget N ρ μ M P Q C) := by
  have e : σ+7*σ = 2*(4*σ) := by ring
  refine price_bound h hc (by linarith [l.pos]) (by rw [e]; exact l.small) l.nn ?_
  rw [e]
  exact l.sums

include h l hc in
theorem defect_bound :
    Bounds d (3*σ) (WindowJets.outside O
      (pay (toll d σ C) L * price N d ρ μ M P (toll d σ C) L))
      (loss (3*σ) r (C*P) (budget N ρ μ M P Q C)) := by
  have g := h.geometry
  have a := paid_bounds h.price g hc (show σ + 2*(3*σ) ≤ ρ by linarith [l.small,l.pos])
  have b := (bounds h O l hc).shrink g (show 2*(3*σ) ≤ 7*σ by linarith [l.pos])
  exact weighted_exterior O (a.mul b g (by linarith [l.pos])) (by linarith [l.pos]) l.margin

include h pos l tr hc in
theorem full :
    Control N u t (N*D) τ d (7*σ) (budget N ρ μ M P Q C) (fun w => (U w)⁻¹) :=
  ⟨_,bounds h O l hc,whole h pos tr⟩

include h pos l tr hc in
theorem window :
    Control N u t (N*D) τ d (7*σ) (budget N ρ μ M P Q C)
      (fun w => actualRtilde (U w) O 0) :=
  ⟨_,bounds h O l hc,fun i a => unshifted h pos tr O a i⟩

include h pos l tr hc in
theorem error_control :
    Control N u t (D+N*D) τ d (3*σ)
      (loss (3*σ) r (C*P) (budget N ρ μ M P Q C))
      (fun w => actualDefect (U w) O 0) :=
  ⟨_,defect_bound h O l hc,zero h pos tr O⟩

end
end XuGap.WeightedWindows
#print axioms XuGap.WeightedWindows.bounds
#print axioms XuGap.WeightedWindows.defect_bound
#print axioms XuGap.WeightedWindows.full
#print axioms XuGap.WeightedWindows.window
#print axioms XuGap.WeightedWindows.error_control
