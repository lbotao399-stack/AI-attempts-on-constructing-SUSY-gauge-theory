import WindowJets.Family

/-! The mixed derivative of order k through K carries both resolvent denominators for k positive, and a single common exponential envelope at both endpoints. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open Matrix ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualResolventExponential851 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open ActualPhysicalWindowDecay851 ActualRowColQuadratic851
variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    {d : G → G → ℝ} {ρ σ m M P Q B : ℝ} {A R : Matrix G G ℝ}
open scoped ContDiff
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {t D : ℝ} {f g : E → ℝ}

variable {U : E → Matrix G G ℝ} {L : Matrix G G ℝ}

variable (h : Family K u t D d ρ m M P U L)

def inversePrice (K : ℕ) (d : G → G → ℝ) (ρ m M P : ℝ) (L : Matrix G G ℝ) :=
  envelope (kernel d ρ m M P) (L + M • (1 : Matrix G G ℝ)) K

def budget (K : ℕ) (ρ m M P Q : ℝ) := amount (mass ρ m M P Q) (P+M) K

include h in
theorem Family.row_price (hs : 0 ≤ σ) (le : σ ≤ ρ) (hq : 0 ≤ Q)
    (sums : ∀ i, ∑ j, Real.exp (-(exponent ρ m M P-σ) * d i j) ≤ Q) :
    Bounds d σ (inversePrice K d ρ m M P L) (budget K ρ m M P Q) :=
  (kernel_bounds h.spec hq sums).envelope
    ((h.price.shrink h.spec.geometry le).add (diag_bound (h.spec.gap.trans h.spec.high)
      h.spec.geometry)) h.spec.geometry hs _

include h in
theorem Family.principal (e : I ↪ G) {v : ℝ} (hv : 0 ≤ v) (i j : I) :
    marked K u (factor M v*t) (K*D)
      (factor M v * inversePrice K d ρ m M P L (e i) (e j))
      (fun w => (shifted U e v w)⁻¹ i j) := by
  have hM := h.spec.gap.trans h.spec.high
  have fp := factor_pos hM hv
  have pp (w : E) : (shifted U e v w).PosDef :=
    shifted_positive e hv (h.positive w)
  have ht := mul_nonneg fp.le h.ht
  have lt := (mul_le_of_le_one_left h.ht (factor_le hM hv)).trans h.lt
  have p := inverse e (fun w => factor M v • shifted U e v w)
    (fun w => (pp w).smul fp) ht lt h.hd
    (fun a b => add_nonneg (h.price.nn a b) (diag_nn hM a b)) (kernel_nn h.spec)
    (h.matrix e hv) (scaled h.spec h.lower h.upper h.weighted e hv) i j
  have q := p.scale ht fp.le
  have eq (w : E) : factor M v * (factor M v • shifted U e v w)⁻¹ i j =
      (shifted U e v w)⁻¹ i j :=
    congrArg (fun A : Matrix I I ℝ => A i j) (undo hM hv _ (pp w))
  simp only [eq] at q
  exact q

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.inversePrice
#print axioms XuGap.WindowJets.budget
#print axioms XuGap.WindowJets.Family.row_price
#print axioms XuGap.WindowJets.Family.principal
