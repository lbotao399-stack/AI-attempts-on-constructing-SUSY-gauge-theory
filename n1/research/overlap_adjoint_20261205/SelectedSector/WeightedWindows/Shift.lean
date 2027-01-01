import WeightedWindows.Budget

/-! Scale the whole shifted matrix before inversion, keeping one factor M/(M+v) on each positive derivative. -/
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

include h in
theorem spectral_data : Spectral d ρ μ M P :=
  ⟨h.geometry,h.decay,h.floor,h.high,h.price.cost⟩

include h in
theorem weighted (i : G) : ∑ a, weightAbs d ρ (U u) i a ≤ P := by
  have e (a : G) : |U u i a| ≤ L i a := by
    simpa only [Real.norm_eq_abs] using cost (h.matrix i a).1.plain
  exact (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
    (e a) (Real.exp_nonneg _)).trans (h.price.row i)

omit [Fintype I] in
include h hv in
theorem matrix (e : I ↪ G) (i a : I) :
    marked N u (factor M v*t) (D*τ (e i)) ((L+M • (1 : Matrix G G ℝ)) (e i) (e a))
      (fun w => (factor M v • shifted U e v w) i a) := by
  have hm := h.floor.trans h.high
  exact (h.matrix (e i) (e a)).1.shift h.pos.le h.small
    (mul_nonneg h.rate (zero_le_one.trans (h.weight _)))
    (factor_pos hm hv).le (factor_le hm hv) _ (factor_diag hm hv e i a)

def price (N : ℕ) (d : G → G → ℝ) (ρ μ M P : ℝ) (Z L : Matrix G G ℝ) :=
  envelope (pay Z (kernel d ρ μ M P)) (pay Z (L + M • (1 : Matrix G G ℝ))) N

def budget (N : ℕ) (ρ μ M P Q C : ℝ) :=
  amount (C*mass ρ μ M P Q) (C*(P+M)) N

include h s in
theorem price_nn (i a : G) : 0 ≤ price N d ρ μ M P Z L i a :=
  env_nn (s.paid (kernel_nn (spectral_data h)))
    (s.paid (fun i a => add_nonneg (h.price.nn i a) (diag_nn (h.floor.trans h.high) i a))) N i a

include h in
theorem price_bound (hc : 0 ≤ C) (hb : 0 ≤ β) (le : σ+β ≤ ρ)
    (hq : 0 ≤ Q) (sums : ∀ i, ∑ a, Real.exp (-(exponent ρ μ M P-(σ+β)) * d i a) ≤ Q) :
    Bounds d β (price N d ρ μ M P (toll d σ C) L) (budget N ρ μ M P Q C) := by
  have b := kernel_bounds (spectral_data h) hq sums
  have a := h.price.add (diag_bound (h.floor.trans h.high) h.geometry)
  exact (paid_bounds b h.geometry hc le_rfl).envelope
    (paid_bounds a h.geometry hc le) h.geometry hb N

end
end XuGap.WeightedWindows
#print axioms XuGap.WeightedWindows.spectral_data
#print axioms XuGap.WeightedWindows.weighted
#print axioms XuGap.WeightedWindows.matrix
#print axioms XuGap.WeightedWindows.price
#print axioms XuGap.WeightedWindows.budget
#print axioms XuGap.WeightedWindows.price_nn
#print axioms XuGap.WeightedWindows.price_bound
