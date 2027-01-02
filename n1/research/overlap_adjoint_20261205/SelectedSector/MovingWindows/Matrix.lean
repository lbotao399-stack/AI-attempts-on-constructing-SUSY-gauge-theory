import MovingWindows.Shelter

/-! Use the spatially weighted covariance bound only at the indices of the marginal. The centered precision bound requires no estimate on excluded sites. -/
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

variable (e : Estimates N u t D τ d σ R M P T C B H U j O)
    (loc : I ↪ G) (geom : Geometry d) (hd : 0 ≤ D) (hm : 0 < M)
    (hw : ∀ i, 0 ≤ τ i) (le : ∀ i, τ (loc i) ≤ L) (hl : 0 ≤ L)

def restricted (U : E → Matrix G G ℝ) (O : NativeWindowRoster G) (loc : I ↪ G) (w : E) :=
  actualWindow (actualSymCovariance (U w) O) loc

omit [Fintype G] [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem hermitian (w : E) : (restricted U O loc w).IsHermitian := by
  apply Matrix.IsHermitian.submatrix
  rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
  unfold actualSymCovariance
  simp [add_comm]

include e geom hd hm hw le hl in
theorem covariance [HasContDiffBump E] :
    ∃ F, F =ᶠ[𝓝 u] restricted U O loc ∧ Safe N u (N*D*L+1) (price M (C*B)) F := by
  obtain ⟨Z,v,f⟩ := e.covariance
  have s := e.decay
  have low := (actualPrincipalBounds _ loc _ _ e.low e.high).1
  refine shelter hm (by positivity) v.cost ?_ (hermitian loc) low
  intro i k
  exact RatioDerivatives.enlarge (f (loc i) (loc k)).1.plain
    (mul_nonneg (by positivity) (hw _)) (mul_le_mul_of_nonneg_left (le i) (by positivity))
    (v.entry geom (by positivity) _ _)

end
end XuGap.MovingWindows
#print axioms XuGap.MovingWindows.restricted
#print axioms XuGap.MovingWindows.hermitian
#print axioms XuGap.MovingWindows.covariance
