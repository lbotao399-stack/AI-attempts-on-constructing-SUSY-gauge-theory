import WindowLog.Bounds

/-! The original covariance floor suffices for both Neumann series. At order zero the two smallness tests cost no extra radius, derivative budget or weight. -/
namespace XuGap.WindowLog
noncomputable section
open scoped BigOperators

open ActualPrincipalGramSpectral851 ActualPhysicalWindowResidual851
open Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C H U V : Matrix G G ℝ} {O : NativeWindowRoster G}
    {M a b q u : ℝ}
open Set
open WindowJets (factor factor_pos factor_le)
variable {B : ℝ}
open WindowJets (Bounds Geometry loss discrepancy Locality Family mass cost window_prices)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {t D ρ μ σ r Q : ℝ} {d : G → G → ℝ}
    {U : E → Matrix G G ℝ} {L : Matrix G G ℝ}

theorem contractions (hm : 0 < M) (hs : 0 ≤ σ) (hr : 0 ≤ r)
    (ok : discrepancy σ r M B ≤ 1/(2*M)) :
    loss σ r M B < 1 ∧ M * discrepancy σ r M B ≤ 1/2 := by
  have v : M * discrepancy σ r M B ≤ 1/2 := by
    rw [le_div_iff₀ (by positivity)] at ok
    linarith
  have e : Real.exp (-σ*r) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hr
  have q : loss σ r M B ^ 2 ≤ 1/2 :=
    calc
      _ = Real.exp (-σ*r) * (M * discrepancy σ r M B) := by unfold discrepancy loss; ring
      _ ≤ Real.exp (-σ*r) * (1/2) := mul_le_mul_of_nonneg_left v (Real.exp_pos _).le
      _ ≤ 1/2 := by linarith
  exact ⟨by nlinarith,v⟩

theorem price_norm (g : Geometry d) (hs : 0 ≤ σ) (b : Bounds d σ L B)
    (e : ∀ i j, ‖A i j‖ ≤ L i j) : ‖A‖ ≤ B := by
  exact row_norm _ b.cost (fun i => (Finset.sum_le_sum fun j _ => e i j).trans (b.rows g hs i))

variable (p : Family 0 x t D d ρ μ M M U L) (z : Locality O d ρ μ M M σ r Q)
    (ok : discrepancy σ r M (mass ρ μ M M Q) ≤ 1/(2*M))

include p z ok in
theorem margins (hr : 0 ≤ r) :
    Bound (U x) O M (mass ρ μ M M Q) (loss σ r M (mass ρ μ M M Q)) ∧
    (actualSymCovariance (U x) O).PosDef ∧
    ‖U x * actualSymCovariance (U x) O - 1‖ ≤
      M * discrepancy σ r M (mass ρ μ M M Q) ∧
    M * discrepancy σ r M (mass ρ μ M M Q) ≤ 1/2 := by
  have hm := p.spec.gap.trans p.spec.high
  have b := window_prices p O z
  have c := contractions hm z.pos.le hr ok
  refine ⟨⟨hm,b.1.cost,b.2.cost,c.1,?_,?_⟩,?_,?_,c.2⟩
  · intro v hv
    exact price_norm p.spec.geometry (by linarith [z.pos] : 0 ≤ 2*σ)
      (b.1.scale (factor_pos hm hv).le) (fun i j => cost (f := fun w => actualRtilde (U w) O v i j) (p.column O hv j i).plain)
  · intro v hv
    exact price_norm p.spec.geometry z.pos.le (b.2.scale (factor_pos hm hv).le)
      (fun i j => cost (f := fun w => actualDefect (U w) O v i j) (p.defect O hv j i).plain)
  · exact ActualSelectedCovarianceDerived851.actualPositiveFromFloor _ (1/(2*M)) (by positivity) (p.floor O z ok).1
  obtain ⟨_,u,w⟩ := p.residual O z
  exact price_norm p.spec.geometry z.pos.le u (fun i j => cost (f := fun y => (U y * actualSymCovariance (U y) O - 1) i j) (w i j).plain)

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.contractions
#print axioms XuGap.WindowLog.price_norm
#print axioms XuGap.WindowLog.margins
