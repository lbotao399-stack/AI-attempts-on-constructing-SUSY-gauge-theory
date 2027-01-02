import WindowJets.Extensions

/-! Identify the physical selected mean without replacing the inverse of each window by the symmetrized covariance. The selected law uses the same windows. -/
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


omit [Fintype I] [DecidableEq I] in
theorem physical_mean (v : Rows G F) (i : I) :
    W.mean v i = - ∑ x, W.entry v i x * fullSelectedSource W v x := by
  have e : ∑ x, W.entry v i x * fullSelectedSource W v x =
      ∑ x ∈ W.patch i, W.entry v i x * fullSelectedSource W v x := by
    exact (Finset.sum_subset (Finset.subset_univ _) (fun x _ bad => by
      simp only [Windows.entry,dif_neg bad,zero_mul])).symm
  rw [e,← Finset.sum_coe_sort (W.patch i) (fun x => W.entry v i x * fullSelectedSource W v x),Windows.mean]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [actualSourceRestriction]
  simp only [Windows.entry,dif_pos x.property]

omit [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E] in
include same in
theorem read_mean (w : E) (i : I) :
    W.mean (V w) i =
      center (fun z => fullSelectedGram W (V z)) O (fun z => fullSelectedSource W (V z)) w
        (W.loc i) := by
  rw [physical_mean W]
  simp only [actualSelectedRtildeEntry W (V w) O same,center,Pi.neg_apply,Matrix.mulVec,
    Matrix.transpose_apply,dotProduct]

omit [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype G] in
include same in
theorem read_marginal (w : E) :
    y • W.cov (V w) = marginal (fun z => fullSelectedGram W (V z)) O W.loc y w := by
  rw [actualSelectedCovSubmatrix W _ O same]
  rfl

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.physical_mean
#print axioms XuGap.WindowJets.read_mean
#print axioms XuGap.WindowJets.read_marginal
