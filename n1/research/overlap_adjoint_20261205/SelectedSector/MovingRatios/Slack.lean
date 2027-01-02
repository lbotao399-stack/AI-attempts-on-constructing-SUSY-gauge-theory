import MovingWindows.Actual

/-! Add a strictly positive summable margin for the local derivative bounds, even when an entire centered jet vanishes. No change to any selected exponent. -/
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

open RatioDerivatives (Small)
open RatioSupport (hit)
variable {G : Type} {H r : ℕ} {q : RatioLabel (Coordinate (l*m)) I → ℝ}

theorem positive {A E : Matrix G G ℝ} (u : ∀ i j, 0 < A i j) (v : ∀ i j, 0 < E i j)
    (i j : G) (t : List G) : 0 < actualRatioChain A (-E) i j t := by
  induction t generalizing i with
  | nil => exact u i j
  | cons x xs ih => rw [RatioWords.step]; exact mul_pos (v _ _) (ih x)

def slack (σ : ℝ) (r : ℕ) :=
  uniform (cell l m (AxialCopies.center l)) loc σ r 1 1 1 1 1

theorem strict (σ : ℝ) (r : ℕ) (i : RatioLabel (Coordinate (l*m)) I) :
    0 < slack loc σ r i := by
  cases i with
  | linear =>
    simp only [slack,uniform,RatioSupport.envelope,RatioSupport.linearCost,one_div,inv_one,
      one_mul,one_pow,Real.sqrt_one]
    exact Real.exp_pos _
  | quadratic =>
    simp only [slack,uniform,RatioSupport.envelope,one_mul,abs_one,Real.sqrt_one]
    exact positive (fun _ _ => mul_pos zero_lt_one (Real.exp_pos _))
      (fun _ _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)) _ _ _

theorem combine (a : Small l m H r loc α σ p) (b : Small l m H r loc α σ q)
    (v : 2*Real.exp (-(σ/800)*r) ≤ 1) :
    Small l m H r loc α (σ/2) (fun i => p i+q i) := by
  refine ⟨fun i => add_nonneg (a.1 i) (b.1 i),?_⟩
  intro y f
  let π := cell l m (AxialCopies.center l)
  have e : f = fun i => hit π H r loc y α p i + hit π H r loc y α q i := by
    funext i
    simp only [f,hit,π,mul_add]
    split <;> simp
  have u := a.2 y
  have w := b.2 y
  rw [e]
  refine ⟨u.1.add w.1,?_⟩
  rw [u.1.tsum_add w.1]
  apply (add_le_add u.2 w.2).trans
  rw [← two_mul,show -(σ/400)*(r:ℝ) = -(σ/800)*r + -(σ/2/400)*r by ring,
    Real.exp_add,← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_nonneg _) v

end
end XuGap.MovingRatios
#print axioms XuGap.MovingRatios.positive
#print axioms XuGap.MovingRatios.slack
#print axioms XuGap.MovingRatios.strict
#print axioms XuGap.MovingRatios.combine
