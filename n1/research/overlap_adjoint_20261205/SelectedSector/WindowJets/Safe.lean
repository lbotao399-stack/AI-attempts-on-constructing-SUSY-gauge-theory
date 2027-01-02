import WindowJets.Read

/-! There is a single affine-row extension with both the complete Gram and the selected covariance positive everywhere. The input estimates concern the original rows at one point only. -/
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


include b p g hp hm le lower l ok same in
theorem safe [HasContDiffBump E] :
    ∃ V' : E → Rows G F, V' =ᶠ[𝓝 u] V ∧ RowsAt K u t D V' J T ∧
      (∀ w, (fullSelectedGram W (V' w)).PosDef) ∧ (∀ w, (W.cov (V' w)).PosDef) := by
  obtain ⟨V₁,e,p₁,h₁⟩ := p.positive W hm lower
  rw [← e.eq_of_nhds] at lower
  have h := p₁.family W b g hp hm le lower h₁
  have s := h.restrict O l W.loc ok
  have f : (W.cov (V₁ u) - (1/(2*(1+N*H)):ℝ) • (1 : Matrix I I ℝ)).PosSemidef := by
    rw [actualSelectedCovSubmatrix W _ O same]
    exact s.2.1
  have hh (w) : (W.cov (V₁ w)).IsHermitian := by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial,Windows.cov_symm]
  have hc (i j) : ContinuousAt (fun w => W.cov (V₁ w) i j) u := by
    obtain ⟨A,_,v⟩ := h.covariance O l
    simp only [actualSelectedCovSubmatrix W _ O same]
    exact (v (W.loc i) (W.loc j)).plain.1.continuous.continuousAt
  have hs : 0 < 1/(2*(1+N*H)) := by have := hm.trans le; positivity
  obtain ⟨c,cc,ec,a₁⟩ := protect (near_floor (U := fun w => W.cov (V₁ w)) hs hc hh f) K
  exact ⟨V₁ ∘ c,(ec.fun_comp V₁).trans e,p₁.pull cc ec,fun w => h₁ (c w),
    fun w => actualPositiveFromFloor _ _ (half_pos hs) (a₁ w)⟩

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.safe
