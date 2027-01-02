import WindowJets.Uniform
import WindowJets.Inverse

/-! The same spectral and derivative data of the full precision control every principal domain, every nonnegative shift and each relevant ordering. -/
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

structure Family (K : ℕ) (u : E) (t D : ℝ) (d : G → G → ℝ) (ρ m M P : ℝ)
    (U : E → Matrix G G ℝ) (L : Matrix G G ℝ) : Prop where
  spec : Spectral d ρ m M P
  positive : ∀ w, (U w).PosDef
  lower : (U u - m • (1 : Matrix G G ℝ)).PosSemidef
  upper : (M • (1 : Matrix G G ℝ) - U u).PosSemidef
  ht : 0 ≤ t
  lt : t ≤ 1
  hd : 0 ≤ D
  price : Bounds d ρ L P
  jets : ∀ i j, marked K u t D (L i j) (fun w => U w i j)

variable (h : Family K u t D d ρ m M P U L)

include h in
theorem Family.real_entry (i j : G) : |U u i j| ≤ L i j := by
  simpa only [Real.norm_eq_abs] using cost (h.jets i j).plain

include h in
theorem Family.weighted (i : G) : ∑ j, weightAbs d ρ (U u) i j ≤ P :=
  (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (h.real_entry i j) (Real.exp_nonneg _)).trans (h.price.row i)

def shifted (U : E → Matrix G G ℝ) (e : I ↪ G) (v : ℝ) (w : E) :=
  actualWindow (U w) e + v • (1 : Matrix I I ℝ)

variable (e : I ↪ G) {v : ℝ} (hv : 0 ≤ v)

omit [Fintype I] in
include h hv in
theorem Family.matrix (i j : I) :
    marked K u (factor M v*t) D ((L+M • (1 : Matrix G G ℝ)) (e i) (e j))
      (fun w => (factor M v • shifted U e v w) i j) := by
  have hm := h.spec.gap.trans h.spec.high
  exact (h.jets (e i) (e j)).shift h.ht h.lt h.hd (factor_pos hm hv).le (factor_le hm hv)
    _ (factor_diag hm hv e i j)

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.Family
#print axioms XuGap.WindowJets.Family.real_entry
#print axioms XuGap.WindowJets.Family.weighted
#print axioms XuGap.WindowJets.shifted
#print axioms XuGap.WindowJets.Family.matrix
