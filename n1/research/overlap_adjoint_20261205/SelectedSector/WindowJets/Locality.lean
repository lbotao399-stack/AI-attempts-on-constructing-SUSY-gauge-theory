import WindowJets.Defect

/-! A geometric sum and the true distance from the center to the complement of its own window suffice. The gap and the row prices determine the exponential rate. -/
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

variable (O : NativeWindowRoster G) {v : ℝ} (hv : 0 ≤ v)

variable {r : ℝ}

structure Locality (O : NativeWindowRoster G) (d : G → G → ℝ)
    (ρ m M P σ r Q : ℝ) : Prop where
  pos : 0 < σ
  small : 2*σ ≤ ρ
  nn : 0 ≤ Q
  sums : ∀ i, ∑ j, Real.exp (-(exponent ρ m M P-2*σ) * d i j) ≤ Q
  margin : ∀ i j, j ∉ O.patch i → r ≤ d j i

def loss (σ r P B : ℝ) := Real.exp (-σ*r)*(P*B)

variable (l : Locality O d ρ m M P σ r Q)

include h l in
theorem window_prices :
    Bounds d (2*σ) (inversePrice K d ρ m M P L) (budget K ρ m M P Q) ∧
    Bounds d σ (outside O (L*inversePrice K d ρ m M P L))
      (loss σ r P (budget K ρ m M P Q)) := by
  have hs := l.pos.le
  have k := h.row_price (show 0 ≤ 2*σ by positivity) l.small l.nn l.sums
  have g := h.spec.geometry
  exact ⟨k,weighted_exterior O
    ((h.price.shrink g l.small).mul k g (by positivity)) hs l.margin⟩

omit [DecidableEq G] in
theorem dominated (g : Geometry d) (hs : 0 ≤ σ) (b : Bounds d σ R B)
    (e : ∀ i j, ‖A i j‖ ≤ R i j) : rowCap A B ∧ colCap A B := by
  simp only [Real.norm_eq_abs] at e
  exact ⟨fun i => (Finset.sum_le_sum fun j _ => e i j).trans (b.rows g hs i),
    fun j => (Finset.sum_le_sum fun i _ => e i j).trans (b.cols g hs j)⟩

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.Locality
#print axioms XuGap.WindowJets.loss
#print axioms XuGap.WindowJets.window_prices
#print axioms XuGap.WindowJets.dominated
