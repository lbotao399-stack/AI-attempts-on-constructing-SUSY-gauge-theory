import RatioDerivatives.Exponent

/-! Bound raw ordered fields by a germ on the literal product of left rotations. One multiplier covers every order, keeping the spatial weight separate. -/
namespace XuGap.RatioDerivatives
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

def Controlled (N : ℕ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ)
    (A C : ℝ) (f : Config m → ℂ) : Prop :=
  ∃ F, F =ᶠ[𝓝 0] (f ∘ ordered (slots h) V 1) ∧ priced N 0 A C F

omit [NeZero m] in
theorem Controlled.bound {A C : ℝ} {f : Config m → ℂ}
    (p : Controlled N V h A C f) (le : n ≤ N) :
    regular 1 f h V ∧ ‖successive 1 f h V‖ ≤ A^n*C := by
  obtain ⟨_,e,u⟩ := p
  have r := evaluate le u.1 e
  exact ⟨r.1,r.2.trans (u.2 _ le)⟩

omit [NeZero m] in
theorem rotations (ht : 0 < t) :
    ordered (slots (WindowLog.normalize t h)) V t = ordered (slots h) V 1 := by
  funext w e
  rw [OrderedLinks.ordered,OrderedLinks.ordered,OrderedLinks.factors,OrderedLinks.factors]
  simp only [WindowLog.normalize,one_smul,smul_comm t (w _),smul_inv_smul₀ ht.ne']

def multiplier (N : ℕ) (D : ℝ) := Real.sqrt ((1+D)^N)

theorem absorb {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {f : E → ℂ} {A C : ℝ} (hd : 0 ≤ D) (ha : 0 ≤ A)
    (p : priced N x (D*A) (C^2) f) :
    priced N x A ((multiplier N D*C)^2) f := by
  refine ⟨p.1,fun i hi => (p.2 i hi).trans ?_⟩
  rw [mul_pow,mul_comm (D^i),mul_assoc,mul_pow,multiplier,Real.sq_sqrt (by positivity)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ hd (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right hd) hi)) (sq_nonneg C)) (pow_nonneg ha _)

end
end XuGap.RatioDerivatives
#print axioms XuGap.RatioDerivatives.Controlled
#print axioms XuGap.RatioDerivatives.Controlled.bound
#print axioms XuGap.RatioDerivatives.rotations
#print axioms XuGap.RatioDerivatives.multiplier
#print axioms XuGap.RatioDerivatives.absorb
