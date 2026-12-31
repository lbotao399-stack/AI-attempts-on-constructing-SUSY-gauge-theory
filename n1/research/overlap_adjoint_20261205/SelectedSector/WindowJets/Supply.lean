import WindowJets.Safe

/-! The exact covariance submatrix and its own inverse satisfy the matrix inputs of the moving normalized marginal. Both constants are independent of the number of coordinates. -/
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
    {K : ℕ} {u : E} {t D : ℝ}

variable {U : E → Matrix G G ℝ} {L : Matrix G G ℝ}

open Sprint19 ActualSelectedGramWindowBinding851 ActualFullGramEnergy851 WickJets
variable {F : Type} [Fintype F] (W : Windows I G) {V : E → Rows G F}
    {J : F → G → ℝ} {a : F → G} {T H N y r : ℝ}

variable (O : NativeWindowRoster G) (same : ∀ i, O.patch (W.loc i) = W.patch i)

variable (b : Prices d ρ a J H N) (p : RowsAt K u t D V J T)
    (g : Geometry d) (hp : 0 < ρ) (hm : 0 < m) (le : m < 1+N*H)
    (lower : (fullSelectedGram W (V u)-m•(1 : Matrix G G ℝ)).PosSemidef)
    (l : Locality O d ρ m (1+N*H) (1+N*H) σ r Q)
    (ok : discrepancy σ r (1+N*H) (mass ρ m (1+N*H) (1+N*H) Q) ≤ 1/(2*(1+N*H)))

variable (pg : ∀ w, (fullSelectedGram W (V w)).PosDef)
    (hy : 0 < y)


def charge (y M B : ℝ) := max (y*B+1) (y*(1/(2*M))/2)⁻¹

include b p g hp hm le lower l ok same pg hy in
theorem supply :
    let B := charge y (1+N*H) (budget K ρ m (1+N*H) (1+N*H) Q)
    0 ≤ B ∧ ∀ᶠ w in 𝓝 u,
      (∀ i j, priced K w (K*(D+D)+1) B (fun x => (y • W.cov (V x)) i j)) ∧
      (∀ i j, ‖(y • W.cov (V w))⁻¹ i j‖ ≤ B) := by
  intro B
  let A := fun w => y • W.cov (V w)
  have h := p.family W b g hp hm le lower pg
  have e := (window_prices h O l).1.cost
  have pos := mul_nonneg hy.le e
  have lt := (lt_add_one _).trans_le (le_max_left _ _ : _ ≤ B)
  refine ⟨pos.trans lt.le,?_⟩
  have v (i j : I) : priced K u (K*(D+D)) (y*budget K ρ m (1+N*H) (1+N*H) Q)
      (fun w => A w i j) := by
    simp only [A,read_marginal W O same]
    exact (h.marginal_entry O l W.loc hy i j).plain
  have hm' := hm.trans le
  have h₀ := (h.restrict O l W.loc ok).2.1.smul hy.le
  rw [smul_sub,smul_smul] at h₀
  have hf : (A u - (y*(1/(2*(1+N*H)))) • (1 : Matrix I I ℝ)).PosSemidef := by
    rw [show A u = _ from read_marginal W O same u]
    exact h₀
  have hh (w) : (A w).IsHermitian := by
    have q : (W.cov (V w)).IsHermitian := by
      rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial,Windows.cov_symm]
    exact q.smul (show IsSelfAdjoint y from rfl)
  have he : 0 < y*(1/(2*(1+N*H))) := by positivity
  have d₀ := p.hd
  apply Filter.Eventually.and
  · exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
      nearby (v i j) (by positivity) pos lt
  filter_upwards [near_floor he (fun i j => (v i j).1.continuous.continuousAt) hh hf] with w hw i j
  exact (inverse_entry (half_pos he) (actualPositiveFromFloor _ _ (half_pos he) hw) hw i j).trans
    (le_max_right _ _)

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.charge
#print axioms XuGap.WindowJets.supply
