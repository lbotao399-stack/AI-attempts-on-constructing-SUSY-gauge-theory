import MovingRatios.Band

/-! Translate actual ordered monomials and their full incidence counts without modifying the coefficients. Equal endpoints contribute twice. -/
namespace XuGap.MovingRatios
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualStoredFaceSelectorPrice851 (anchor)
open ColumnWeights (project)
open PhysicalWindows (Coordinate cell distance roster radius)
open LocalRows (tau)
open SourceWeights (moment)
open WeightedWindows (windowRate shell budget)
open OrderedLinks (Actual ordered slots evaluate regular successive)
open WickJets (priced)
open Matrix Filter Topology
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open RatioSupport (uniform separation start)
open scoped ContDiff
variable {m l n N P : ℕ} [NeZero l] [NeZero m]
    {o : ActualNativeFaceSelectorBall851.Site m}
    {g g₀ c t D W ρ μ M B T R K : ℝ} {β : ℂ}
    {Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {a : Config m → Coordinate (l*m) → ℝ}
    {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
variable {I : Type} {O : NativeWindowRoster (Coordinate (l*m))}
    {σ α D₀ : ℝ} (loc : I ↪ Coordinate (l*m))
    {p : RatioLabel (Coordinate (l*m)) I → ℝ}
    {U : (Fin n → ℝ) → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {j : (Fin n → ℝ) → Coordinate (l*m) → ℝ}
open RatioDerivatives (Small Estimate)
open KernelJets (count monomial Selection Variation Motion)
variable {H r : ℕ} {t₀ : ℝ}
    [Fintype I] [DecidableEq I] {Γ : Type} [Fintype Γ]
    (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I)
    {x : RatioLabel (Coordinate (l*m)) I → ℝ}
    (u : Ready N P o V h Y a O β g loc K x)

variable {G : Type}

def pair : RatioLabel G I → I × Option I
  | .linear i => (i,none)
  | .quadratic i j _ _ => (i,some j)

omit [Fintype I] [DecidableEq I] in
theorem read (q : RatioLabel G I) (z : I → ℝ) :
    (monomial (pair q) z : ℂ) = ((ratioEndpoints q).map fun i => (z i:ℂ)).prod := by
  cases q <;> simp [monomial,pair,ratioEndpoints]

omit [Fintype I] in
theorem incidence (q : RatioLabel G I) (i : I) :
    count (pair q) i = endpointMult (ratioEndpoints q) i := by
  cases q <;> simp [count,pair,ratioEndpoints,endpointMult,List.count_cons,add_comm]

variable (e : Estimate N P o V h Y a O β g loc p)

omit [Fintype I] [DecidableEq I] [Fintype Γ] in
include e in
theorem choose (nn : ∀ i, 0 ≤ p i) (lt : ∀ i, p i < x i) (i : Γ) :
    ∃ f, f =ᶠ[𝓝 0] ((fun Z => ratioCoefficient (Y Z) O (a Z) β g loc (lab i)) ∘
        ordered (slots h) V 1) ∧
      ∀ᶠ w in 𝓝 (0:Fin n → ℝ), priced N w (tau P o (project (loc (start (lab i))))+1)
        ((x (lab i))^2) f := by
  obtain ⟨f,v,b⟩ := (e (lab i)).1
  exact ⟨f,v,WindowJets.nearby b LocalRows.tau_nn (sq_nonneg _)
    (pow_lt_pow_left₀ (lt _) (nn _) (by decide))⟩

end
end XuGap.MovingRatios
#print axioms XuGap.MovingRatios.pair
#print axioms XuGap.MovingRatios.read
#print axioms XuGap.MovingRatios.incidence
#print axioms XuGap.MovingRatios.choose
