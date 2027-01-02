import RatioDerivatives.Scalar

/-! Apply the ordered product estimate directly to the full physical residual and force. The spectral discrepancy threshold remains at order zero. -/
namespace XuGap.RatioDerivatives
noncomputable section
open scoped BigOperators

open WickJets (priced)
open WindowJets (decay Geometry Bounds)
open WeightedWindows (Travel toll)
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {G I : Type} {N : ℕ} {D B C M P Q T H K L σ ρ t R : ℝ}
  {τ : G → ℝ} {d : G → G → ℝ} {Z A V : Matrix G G ℝ}
  {U F : E → Matrix G G ℝ} {j : E → G → ℝ}
open WindowJets (discrepancy)
open ActualSelectedWindowMean851 (actualFullMean)
open RatioSupport (uniform separation start)
open ActualNativeFaceSelectorBall851 (Site)
variable [Fintype G] [DecidableEq G] {O : NativeWindowRoster G} {m : ℕ} [NeZero m]
    {g g₀ c D₀ : ℝ} {β : ℂ} (π : G → Site m) (loc : I ↪ G)
variable {μ r : ℝ} {W : Matrix G G ℝ}
open ColumnWeights (Precision)
open WeightedWindows (Estimates lossCost)
variable (p : Precision N x t D τ d ρ μ M P T U j W)
  (e : Estimates N x t D τ d σ (R/25) M P T C B K U j O)

def rate (N : ℕ) (D : ℝ) := D+(N*D+(D+N*D))+D

include p e in
theorem windows (hr : 0 ≤ R) (le : σ/2 ≤ ρ)
    (s : Travel N τ (toll d (σ/2) H)) (hh : 0 ≤ H) :
    Inputs N x t (rate N D) τ d (σ/2) R (P+1) (extra N H P B C) T U j O := by
  have hd := p.rate
  have ht := p.constant
  have hw := s.nn
  have b := covers N e.decay hr p.price.cost hh B C
  have k : 0 ≤ rate N D := by unfold rate; positivity
  refine ⟨k,p.pos.le,p.small,ht,hw,?_,?_⟩
  · intro i
    have w := enlarge (e.force i) (mul_nonneg k (hw _)) le_rfl
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b.1 ht) p.pos.le)
    simpa only [WindowJets.center,actualFullMean,Matrix.neg_mulVec,rate] using w
  obtain ⟨Z,v,u⟩ := e.residual
  have l : 2*(σ/2) ≤ σ := by linarith
  have q := residual (v.shrink p.geometry l) (F:=fun w => U w * actualSymCovariance (U w) O - 1)
    (fun i j => (u i j).1.plain) (by positivity) (show _ ≤ rate N D from le_add_of_nonneg_right hd)
    hw hh b.2
  have a := terminal (U:=U) p.price p.geometry (fun i j => (p.matrix i j).1.plain)
    hd (show D ≤ rate N D by unfold rate; linarith [mul_nonneg (Nat.cast_nonneg N) hd]) hw le (le_add_of_nonneg_right zero_le_one)
  exact chain s k q a

end
end XuGap.RatioDerivatives
#print axioms XuGap.RatioDerivatives.rate
#print axioms XuGap.RatioDerivatives.windows
