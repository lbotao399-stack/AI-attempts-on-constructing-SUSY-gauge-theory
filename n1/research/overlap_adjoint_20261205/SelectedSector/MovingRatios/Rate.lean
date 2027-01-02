import MovingRatios.Data

/-! Only the derivative order sees the number of selected labels or the direction and displacement costs. The undifferentiated weights keep their original neighborhood sums. -/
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
variable {c₁ : Selection Γ I N (0:Fin n → ℝ)}
    (z : Realizes loc lab N P o V h Y a O β g x c₁)
    {A : (Fin n → ℝ) → Matrix I I ℝ}
    {J : Type} [Fintype J] [DecidableEq J]
    {b : (Fin n → ℝ) → J → Fin 3 → ℝ} {S : Set (I → ℝ)}
    (links : J ↪ Link (l*m)) (order : J × Fin 3 ≃ I) (s : Finset J)
    {E₀ L C : ℝ}
    (e : MovingWindows.Agreement loc order (V:=V) (Y:=Y) (a:=a) (O:=O) h A b)
    (motion : MovingWindows.Moving links order s N t g W D L C B M T E₀ β A b S V h)

open KernelJets (endpointRate expense)
open MovingWindows (scoreRate velocity meanRate)

def factorRate (N d i : ℕ) (R H L : ℝ) :=
  expense N Complex.exp 0 * ((i:ℝ)*endpointRate H R (L+1) d)

def totalRate (N d i j : ℕ) (t g W D L C B M T E₀ : ℝ) (β : ℂ) :=
  scoreRate N d j t g W D L C B M T E₀ β +
    factorRate N d i (t/g) (velocity N E₀ W L + meanRate N D L C B T) L

omit [DecidableEq I] in
include z in
theorem cost (bound : ∀ i, tau P o (project (loc i)) ≤ L) (R H : ℝ) :
    c₁.rate R H ≤ factorRate N (Fintype.card I) (Fintype.card Γ) R H L := by
  rw [Selection.rate,factorRate,z.2.2.1]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (KernelJets.expense_one _ _ _))
  rw [← nsmul_eq_mul,← Finset.card_univ (α:=Γ),← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold endpointRate
  exact mul_le_mul_of_nonneg_right (add_le_add_left (add_le_add_left (bound _) _) _) (by positivity)

omit [Fintype J] in
include z motion in
theorem factors (hn : 1 ≤ N) (bound : ∀ i, tau P o (project (loc i)) ≤ L) :
    let d := Fintype.card I
    let j := s.card
    let R := totalRate N d (Fintype.card Γ) j t g W D L C B M T E₀ β
    let Z := HeldChart.argument order s 0 (MovingWindows.copies links V h) b g (S:=S)
    Variation N 0 R (fun y : S => ∏ i, GroupedPaths.ratioPrice (count ∘ (pair ∘ lab)) (x ∘ lab) i y.val)
      (fun y w => MovingWindows.adjust links order s g V h β A b y w *
        KernelJets.ratios Z c₁.endpoints c₁.coefficient y w) := by
  intro d j R Z
  have v := MovingWindows.variation links order s motion hn
  have q := Selection.variation motion c₁ hn
  have p := v.mul (q.increase (cost loc lab z bound _ _))
  simp only [one_mul,z.1,z.2.1] at p
  rw [z.1]
  exact p

end
end XuGap.MovingRatios
#print axioms XuGap.MovingRatios.factorRate
#print axioms XuGap.MovingRatios.totalRate
#print axioms XuGap.MovingRatios.cost
#print axioms XuGap.MovingRatios.factors
