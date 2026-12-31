import WindowJets.Mean
import WindowJets.Marginal
import OriginalActualFullGramEnergy851

/-! Real physical rows carry their applied channel weights. Project only the input coordinates, leaving the full retained row roster and its affine offsets unchanged. -/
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

open Sprint19 ActualSelectedGramWindowBinding851 ActualFullGramEnergy851 WickJets
variable {F : Type} [Fintype F] (W : Windows I G) {V : E → Rows G F}
    {J : F → G → ℝ} {a : F → G} {T H N : ℝ}


def rowWeight (d : G → G → ℝ) (ρ : ℝ) (a : F → G) (J : F → G → ℝ)
    (i : F) (x : G) := J i x * Real.exp (ρ*d (a i) x)

structure Prices (d : G → G → ℝ) (ρ : ℝ) (a : F → G) (J : F → G → ℝ)
    (H N : ℝ) : Prop where
  nn : ∀ i x, 0 ≤ J i x
  hr : 0 ≤ H
  hc : 0 ≤ N
  row : ∀ i, ∑ x, rowWeight d ρ a J i x ≤ H
  col : ∀ x, ∑ i, rowWeight d ρ a J i x ≤ N

structure RowsAt (K : ℕ) (u : E) (t D : ℝ) (V : E → Rows G F)
    (J : F → G → ℝ) (T : ℝ) : Prop where
  ht : 0 ≤ t
  lt : t ≤ 1
  hd : 0 ≤ D
  hf : 0 ≤ T
  linear : ∀ i x, marked K u t D (J i x) (fun w => (V w).L i x)
  offset : ∀ i, priced K u D (t*T) (fun w => (V w).f i)

variable (p : RowsAt K u t D V J T)

omit [Fintype I] [Fintype G] [Fintype F] [DecidableEq I] in
include p in
theorem RowsAt.project (i : F) (x : G) :
    marked K u t D (J i x) (fun w => W.coeff (V w) i x) := by
  by_cases e : x ∈ W.active
  · simpa only [Windows.coeff,if_pos e] using p.linear i x
  simp only [Windows.coeff,if_neg e]
  exact fixed 0 (by rw [norm_zero]; exact (p.linear i x).nn) p.ht p.hd

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.rowWeight
#print axioms XuGap.WindowJets.Prices
#print axioms XuGap.WindowJets.RowsAt
#print axioms XuGap.WindowJets.RowsAt.project
