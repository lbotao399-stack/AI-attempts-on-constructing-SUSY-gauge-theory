import RatioWords.Decay

/-! The common Gaussian residual and the two distinct matrix residuals. The source carries its original small factor even at order zero. -/
namespace XuGap.RatioWords
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked
open Matrix ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open WindowJets (Bounds Geometry decay)
variable {G I Γ : Type} {A E : Matrix G G ℝ} {d : G → G → ℝ}
  {σ P Q e a t L H K : ℝ}
open WindowJets (Control Locality Family cost mass discrepancy)
open ActualSelectedWindowMean851 (actualFullMean)
variable [Fintype G]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : X}
  {N : ℕ} {D ρ μ M B T r S : ℝ} {U : X → Matrix G G ℝ} {j : G → ℝ}
variable [DecidableEq G] {O : NativeWindowRoster G}
  {β : ℂ} {g : ℝ} {loc : I ↪ G}

def Entries (A : Matrix G G ℝ) (O : NativeWindowRoster G) (j : G → ℝ)
    (d : G → G → ℝ) (σ M B L : ℝ) : Prop :=
  (∀ i k, Real.sqrt |A i k| ≤ decay d (σ/2) (Real.sqrt M) i k) ∧
  (∀ i k, Real.sqrt |(A * actualSymCovariance A O - 1) i k| ≤
    decay d (σ/2) (Real.sqrt B) i k) ∧
  ∀ i, |(A *ᵥ actualFullMean A O j + j) i| ≤ L

theorem entries (p : Family 0 u t D d ρ μ M M U E) (z : Locality O d ρ μ M M σ r Q)
    (hT : 0 ≤ T) (s : ∀ i, ‖j i‖ ≤ t*T) :
    Entries (U u) O j d σ M (M*discrepancy σ r M (mass ρ μ M M Q))
      (t*(M*discrepancy σ r M (mass ρ μ M M Q)*T)) := by
  refine ⟨(control (p.gram_control O z)).2,(control (p.residual O z)).2,?_⟩
  have src (i : G) : WickJets.priced 0 u 0 (t*T) (fun _ => j i) :=
    (WindowJets.base (t := t) contDiff_const (s i)).plain
  intro i
  have h := p.mean_residual O z (fun _ => j) le_rfl hT src i
  simpa only [Real.norm_eq_abs,actualFullMean,Matrix.neg_mulVec,WindowJets.center,
    WindowJets.budget,WindowJets.amount] using
    cost (f := fun w => (U w *ᵥ WindowJets.center U O (fun _ => j) w + j) i) h

theorem linear (v : Entries A O j d σ M B L) (β : ℂ) (g : ℝ) (loc : I ↪ G) (i : I) :
    ratioPrice A O j β g loc (.linear i) ≤ Real.sqrt (‖-β*(g:ℂ)‖*L) := by
  rw [ratioPrice,ratioCoefficient,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (v.2.2 _) (norm_nonneg _))

theorem quadratic (v : Entries A O j d σ M B L) (β : ℂ) (g : ℝ) (loc : I ↪ G)
    (i k : I) (x : G) (l : List G) :
    ratioPrice A O j β g loc (.quadratic i k x l) ≤ Real.sqrt ‖β*(g:ℂ)^2/2‖ *
      actualRatioChain (decay d (σ/2) (Real.sqrt M)) (-(decay d (σ/2) (Real.sqrt B)))
        (loc i) (loc k) (x::l) := by
  rw [ratioPrice,ratioCoefficient,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Real.sqrt_mul (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (half v.1 v.2.1 _ _ _) (Real.sqrt_nonneg _)

end
end XuGap.RatioWords
#print axioms XuGap.RatioWords.Entries
#print axioms XuGap.RatioWords.entries
#print axioms XuGap.RatioWords.linear
#print axioms XuGap.RatioWords.quadratic
