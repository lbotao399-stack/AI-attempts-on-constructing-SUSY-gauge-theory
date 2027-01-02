import MovingRatios.Endpoints

/-! Supply the analytic selection at one entire ordered chart and identify its center with the physical Mayer factors. -/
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

def Realizes (N P : ℕ) (o : ActualNativeFaceSelectorBall851.Site m)
    (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (β : ℂ) (g : ℝ) (x : RatioLabel (Coordinate (l*m)) I → ℝ)
    (c : Selection Γ I N (0:Fin n → ℝ)) :=
  c.endpoints = pair ∘ lab ∧ c.x = x ∘ lab ∧
  c.r = (fun i => tau P o (project (loc (start (lab i))))+1) ∧
  ∀ᶠ w in 𝓝 (0:Fin n → ℝ), ∀ i, let Z := ordered (slots h) V 1 w
    c.coefficient i w = ratioCoefficient (Y Z) O (a Z) β g loc (lab i)

omit [Fintype I] in
include u in
theorem realize : ∃ c, Realizes loc lab N P o V h Y a O β g x c := by
  obtain ⟨p,nn,lt,e⟩ := u.2
  choose f eq b using choose loc lab e nn lt
  have z := u.1 lab
  refine ⟨⟨pair ∘ lab,f,x ∘ lab,fun i => tau P o (project (loc (start (lab i))))+1,
    fun _ => z.1 _,fun _ => z.2.1 _,fun _ => add_nonneg LocalRows.tau_nn zero_le_one,b⟩,
    rfl,rfl,rfl,eventually_all.mpr ?_⟩
  exact eq

variable {c : Selection Γ I N (0:Fin n → ℝ)}
    (z : Realizes loc lab N P o V h Y a O β g x c)

omit [Fintype I] [DecidableEq I] [Fintype Γ] in
include z in
theorem center (i : Γ) (y : I → ℝ) :
    c.center i y = selectedRatioMayer (Y V) O (a V) β g loc lab i y := by
  have e := z.2.2.2.self_of_nhds i
  simp only [OrderedLinks.center] at e
  rw [Selection.center,e,z.1,Function.comp_apply,read,selectedRatioMayer,ratioExponent]

end
end XuGap.MovingRatios
#print axioms XuGap.MovingRatios.Realizes
#print axioms XuGap.MovingRatios.realize
#print axioms XuGap.MovingRatios.center
