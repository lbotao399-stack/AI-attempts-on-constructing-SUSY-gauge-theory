import WindowJets.Retract

/-! Prove persistence of a strict real floor directly on the Hermitian subspace by estimating the row and column sums of the change. -/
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


omit [NormedSpace ℝ E]

omit [DecidableEq G] in
theorem near_caps (hm : 0 < m) (c : ∀ i j, ContinuousAt (fun w => U w i j) u) :
    ∀ᶠ w in 𝓝 u, rowCap (U w-U u) m ∧ colCap (U w-U u) m := by
  apply Filter.Eventually.and
  · apply eventually_all.mpr
    intro i
    have t : ContinuousAt (fun w => ∑ j, |U w i j-U u i j|) u :=
      by unfold ContinuousAt; exact tendsto_finsetSum _ (fun j _ => ((c i j).sub continuousAt_const).abs)
    exact (t.eventually (gt_mem_nhds (by simpa using hm))).mono fun _ h => le_of_lt h
  apply eventually_all.mpr
  intro j
  have t : ContinuousAt (fun w => ∑ i, |U w i j-U u i j|) u :=
    by unfold ContinuousAt; exact tendsto_finsetSum _ (fun i _ => ((c i j).sub continuousAt_const).abs)
  exact (t.eventually (gt_mem_nhds (by simpa using hm))).mono fun _ h => le_of_lt h

theorem near_floor (hm : 0 < m) (c : ∀ i j, ContinuousAt (fun w => U w i j) u)
    (s : ∀ w, (U w).IsHermitian)
    (p : (U u - m•(1 : Matrix G G ℝ)).PosSemidef) :
    ∀ᶠ w in 𝓝 u, (U w - (m/2)•(1 : Matrix G G ℝ)).PosSemidef := by
  filter_upwards [near_caps (half_pos hm) c] with w hw
  have h := (actualSymmetricRowColBounds _ _ ((s w).sub (s u)) hw.1 hw.2).2
  have eq : (U u-m•(1 : Matrix G G ℝ)) + ((U w-U u)+(m/2)•(1 : Matrix G G ℝ)) =
      U w-(m/2)•(1 : Matrix G G ℝ) := by
    rw [show m•(1 : Matrix G G ℝ) = (m/2)•(1 : Matrix G G ℝ)+(m/2)•(1 : Matrix G G ℝ)
        by rw [← add_smul,add_halves]]
    abel
  rw [← eq]
  exact p.add h

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.near_caps
#print axioms XuGap.WindowJets.near_floor
