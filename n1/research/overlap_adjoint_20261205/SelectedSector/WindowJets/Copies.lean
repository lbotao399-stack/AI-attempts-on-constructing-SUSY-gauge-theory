import WindowJets.Offsets

/-! The comparison coupling, true background copies and the affine mean determine the moving link map on the protected chart. -/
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


open ActualFiniteSU2OverlapU01 HeldChart
open scoped Matrix.Norms.Operator
variable {X : Type} [Fintype X] (order : X × Fin 3 ≃ I) (hold : Finset X)

omit [Fintype I] [DecidableEq I] in
include b p g hp hm le lower l same pg in
theorem copies (ht : 0 < t) :
    let C := (K*(D+D)+(D+D)+1)*(budget K ρ m (1+N*H) (1+N*H) Q*(N*T)+1)
    0 ≤ C ∧ ∀ᶠ w in 𝓝 u, ∀ i ∈ hold, speed K w t C (fun x => offsets W V order x i) := by
  have h := p.family W b g hp hm le lower pg
  have nn := (window_prices h O l).1.cost
  have hn := b.hc
  have hf := p.hf
  have d₀ := p.hd
  have a (j : X) := velocity ht (by show 0 ≤ K*(D+D)+(D+D); positivity)
    (by show 0 ≤ budget K ρ m (1+N*H) (1+N*H) Q*(N*T); positivity)
    (mean_price W O same b p g hp hm le lower l pg order j)
  refine ⟨?_,?_⟩
  · exact mul_nonneg (show 0 ≤ K*(D+D)+(D+D)+1 by positivity)
      (show 0 ≤ budget K ρ m (1+N*H) (1+N*H) Q*(N*T)+1 by positivity)
  exact (eventually_all.mpr a).mono fun _ e j _ => e j

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.copies
