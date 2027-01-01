import MovingWindows.Matrix

/-! The same restricted mean is read in triples by the held chart. The only spatial maximum needed is over the selected coordinates. -/
namespace XuGap.MovingWindows
noncomputable section
open scoped BigOperators

open Matrix WickJets Filter Topology
open ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualResolventExponential851 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open ActualPhysicalWindowDecay851 ActualRowColQuadratic851
open WindowJets (Geometry near_floor protect)
open WeightedWindows (Both Estimates)
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {N : ℕ} {G I : Type} [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    {O : NativeWindowRoster G} {τ : G → ℝ} {d : G → G → ℝ}
    {D t R M B C T P H σ L b : ℝ} {U : E → Matrix G G ℝ} {j : E → G → ℝ}
    {A : E → Matrix I I ℝ}
variable {J : Type} [Fintype J]
    (e : Estimates N u t D τ d σ R M P T C B H U j O)
    (loc : I ↪ G) (order : J × Fin 3 ≃ I) (hd : 0 ≤ D) (ht : 0 < t)
    (hw : ∀ i, 0 ≤ τ i) (le : ∀ i, τ (loc i) ≤ L) (hl : 0 ≤ L)

def blocks (U : E → Matrix G G ℝ) (j : E → G → ℝ) (O : NativeWindowRoster G)
    (loc : I ↪ G) (order : J × Fin 3 ≃ I) (w : E) (i : J) (k : Fin 3) :=
  WindowJets.center U O j w (loc (order (i,k)))

def meanRate (N : ℕ) (D L C B T : ℝ) :=
  ((N*D+D)*L+1)*(C*(C*B)*T+1)

omit [Fintype I] [DecidableEq I] in
include e hd ht hw le hl in
theorem mean (ht' : 0 ≤ T) (hc : 0 ≤ C) :
    0 ≤ meanRate N D L C B T ∧ ∀ᶠ w in 𝓝 u, ∀ i,
      HeldChart.speed N w t (meanRate N D L C B T) (fun y => blocks U j O loc order y i) := by
  have v := e.covariance
  obtain ⟨_,q,_⟩ := v
  have hn := q.cost
  have a := mul_nonneg (mul_nonneg hc hn) ht'
  refine ⟨by unfold meanRate; positivity,?_⟩
  apply eventually_all.mpr
  intro i
  apply WindowJets.velocity ht (by positivity : 0 ≤ (N*D+D)*L) a
  refine WindowJets.coordinates (fun k => ?_) (by positivity) (by positivity)
  exact RatioDerivatives.enlarge (e.mean (loc (order (i,k)))) (mul_nonneg (by positivity) (hw _))
    (mul_le_mul_of_nonneg_left (le _) (by positivity)) le_rfl

end
end XuGap.MovingWindows
#print axioms XuGap.MovingWindows.blocks
#print axioms XuGap.MovingWindows.meanRate
#print axioms XuGap.MovingWindows.mean
