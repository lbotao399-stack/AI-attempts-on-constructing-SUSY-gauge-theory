import WindowJets.Nearby

/-! Pull the affine rows back by a single smooth map equal to the identity near the physical point. The only spectral input is the centered lower bound. -/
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
    {J : F → G → ℝ} {a : F → G} {T H N : ℝ}


variable (p : RowsAt K u t D V J T)
    (hm : 0 < m) (lower : (fullSelectedGram W (V u)-m•(1 : Matrix G G ℝ)).PosSemidef)

omit [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] [Fintype F] in
include p in
theorem RowsAt.pull {c : E → E} (hc : ContDiff ℝ K c) (eq : c =ᶠ[𝓝 u] id) :
    RowsAt K u t D (V ∘ c) J T :=
  ⟨p.ht,p.lt,p.hd,p.hf,fun i j => local_mark hc eq (p.linear i j),
    fun i => local_price hc eq (p.offset i)⟩

omit [Fintype I] [DecidableEq I] in
include p lower hm in
theorem RowsAt.positive [HasContDiffBump E] :
    ∃ V' : E → Rows G F, V' =ᶠ[𝓝 u] V ∧ RowsAt K u t D V' J T ∧
      ∀ w, (fullSelectedGram W (V' w)).PosDef := by
  have e := near_floor (U := fun w => fullSelectedGram W (V w)) hm
    (fun i j => (p.gram W i j).plain.1.continuous.continuousAt)
    (fun w => fullGramHermitian W (V w)) lower
  obtain ⟨c,hc,eq,h⟩ := protect e K
  exact ⟨V ∘ c,eq.fun_comp V,p.pull hc eq,fun w =>
    actualPositiveFromFloor _ _ (half_pos hm) (h w)⟩

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.RowsAt.pull
#print axioms XuGap.WindowJets.RowsAt.positive
