import MovingWindows.Scale

/-! Use the principal covariance itself before inversion. A strict neighborhood floor and a smooth retraction provide the positive extension without changing its germ. -/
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

def price (M B : ℝ) := max (B+1) (1/(2*M)/2)⁻¹

def Safe (N : ℕ) (u : E) (D B : ℝ) (A : E → Matrix I I ℝ) : Prop :=
  (∀ w, (A w).PosDef) ∧ 0 ≤ D ∧ 0 ≤ B ∧
    ∀ᶠ w in 𝓝 u, (∀ i k, priced N w D B (fun z => A z i k)) ∧ (∀ i k, ‖(A w)⁻¹ i k‖ ≤ B)

theorem shelter [HasContDiffBump E] (hm : 0 < M) (hd : 0 ≤ D) (hb : 0 ≤ B)
    (e : ∀ i k, priced N u D B (fun z => A z i k))
    (s : ∀ w, (A w).IsHermitian)
    (l : (A u - (1/(2*M):ℝ) • (1 : Matrix I I ℝ)).PosSemidef) :
    ∃ F, F =ᶠ[𝓝 u] A ∧ Safe N u (D+1) (price M B) F := by
  have h : 0 < 1/(2*M) := by positivity
  have n := near_floor h (fun i k => (e i k).1.continuous.continuousAt) s l
  obtain ⟨c,v,g,b⟩ := protect n N
  have pos (w) := actualPositiveFromFloor _ _ (half_pos h) (b w)
  have lt : B < price M B := (lt_add_one _).trans_le (le_max_left _ _)
  refine ⟨A ∘ c,g.fun_comp A,pos,by positivity,hb.trans lt.le,?_⟩
  refine Filter.Eventually.and ?_ (Eventually.of_forall fun w i k =>
    (WindowJets.inverse_entry (half_pos h) (pos w) (b w) i k).trans (le_max_right _ _))
  exact eventually_all.mpr fun i => eventually_all.mpr fun k =>
    WindowJets.nearby (WindowJets.local_price v g (e i k)) hd hb lt

end
end XuGap.MovingWindows
#print axioms XuGap.MovingWindows.price
#print axioms XuGap.MovingWindows.Safe
#print axioms XuGap.MovingWindows.shelter
