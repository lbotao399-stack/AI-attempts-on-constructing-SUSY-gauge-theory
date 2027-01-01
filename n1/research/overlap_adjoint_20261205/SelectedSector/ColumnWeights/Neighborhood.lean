import ColumnWeights.Interval

/-! Make all inverses well-defined on one smooth representative by pulling the entire row array back along one map. Derivatives and the true common germ are preserved. -/
namespace XuGap.ColumnWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open WindowJets (marked Prices RowsAt rowWeight gramWeight Bounds)
open WickJets (priced)
open LocalRows (tau tau_nn)
open SourceWeights (moment moment_nn)
open AxialCopies (center)
open PhysicalWindows (Coordinate distance)
open Sprint19 (Rows Windows)
open ActualSelectedGramWindowBinding851 (fullSelectedGram fullSelectedSource)
open Filter Topology
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P l m : ℕ} [NeZero l] [NeZero m]
    {t D ρ σ B C T R : ℝ}
    {o : ActualNativeFaceSelectorBall851.Site m} {x : E}
    {F X : Type} [Fintype F] {V : E → Rows (Coordinate (l*m)) F}
    {a : F → Coordinate (l*m)} {J : F → Coordinate (l*m) → ℝ}
    {y z : Coordinate (l*m)}
    (q : Weighted N P o x t D V a J T)
    (p : Prices (distance l m (center l)) ρ a J R C) (hρ : 0 < ρ)
    (W : Windows X (Coordinate (l*m)))

omit [Fintype F] in
include q in
theorem Weighted.pull {c : E → E} (hc : ContDiff ℝ N c) (eq : c =ᶠ[𝓝 x] id) :
    Weighted N P o x t D (V ∘ c) a J T :=
  ⟨q.pos,q.small,q.rate,q.cost,
    fun i y => WindowJets.local_mark hc eq (q.linear i y),
    fun i => WindowJets.local_price hc eq (q.source i)⟩

include q in
theorem Weighted.extend [HasContDiffBump E] {μ : ℝ} (hm : 0 < μ)
    (floor : (fullSelectedGram W (V x) - μ •
      (1 : Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)).PosSemidef) :
    ∃ V' : E → Rows (Coordinate (l*m)) F, V' =ᶠ[𝓝 x] V ∧
      Weighted N P o x t D V' a J T ∧ ∀ w, (fullSelectedGram W (V' w)).PosDef := by
  have e := WindowJets.near_floor (U := fun w => fullSelectedGram W (V w)) hm
    (fun i j => (q.gram zero_lt_one W i j).plain.1.continuous.continuousAt)
    (fun w => ActualFullGramEnergy851.fullGramHermitian W (V w)) floor
  obtain ⟨c,hc,eq,b⟩ := WindowJets.protect e N
  exact ⟨V ∘ c,eq.fun_comp V,q.pull hc eq,fun w =>
    ActualSelectedCovarianceDerived851.actualPositiveFromFloor _ _ (half_pos hm) (b w)⟩

variable {μ : ℝ} (low : 0 < μ) (lt : μ < 1)
    (floor : (fullSelectedGram W (V x) -
      μ • (1 : Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)).PosSemidef)

include q p hρ low lt floor in
theorem Weighted.realize [HasContDiffBump E] :
    ∃ V' : E → Rows (Coordinate (l*m)) F, V' =ᶠ[𝓝 x] V ∧
      (∀ w, (fullSelectedGram W (V' w)).PosDef) ∧
      Precision N x t (D+D) (fun z => tau P o (project z)) (distance l m (center l))
        (ρ/2) μ (1+C*R) (moment (ρ/2) (P*N)*(1+C*R)) (C*(moment ρ (P*N)*T))
        (fun w => fullSelectedGram W (V' w)) (fun w => fullSelectedSource W (V' w))
        (precisionPrice N P ρ a J) := by
  obtain ⟨V',eq,b,positive⟩ := q.extend W low floor
  exact ⟨V',eq,positive,b.precision p hρ W low lt (by rwa [eq.eq_of_nhds])⟩

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.Weighted.pull
#print axioms XuGap.ColumnWeights.Weighted.extend
#print axioms XuGap.ColumnWeights.Weighted.realize
