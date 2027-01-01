import RatioSupport.Global

/-! The delayed comparison-coupling bound gives a uniform actual linear envelope. The defect retains its full square-root exponential on each ordered edge. -/
namespace XuGap.RatioSupport
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
variable {m : ℕ} [NeZero m] {x y z : Site m} {r H : ℕ}
variable {G : Type} (cell : G → Site m)
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open Matrix
open WindowJets (Geometry Bounds decay)
variable {I Γ : Type} {σ α τ u a b M B L D K : ℝ} {A : Matrix G G ℝ}
variable (loc : I ↪ G) {S P : ℝ}
variable [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] {V : ℝ}
open WindowJets (discrepancy)
variable {g g₀ c T t R : ℝ} {β : ℂ} {O : NativeWindowRoster G} {j : G → ℝ}

def linearCost (D c M B T : ℝ) := Real.sqrt (D/c*((M*B)^2*T))

theorem residual (σ r M B : ℝ) :
    Real.sqrt (M*discrepancy σ (r/25) M B) =
      |M*B| * Real.exp (-(σ/50)*r) := by
  rw [RatioWords.identity,Real.sqrt_mul (by positivity),Real.sqrt_sq (Real.exp_nonneg _),
    Real.sqrt_sq_eq_abs,mul_comm]

theorem linPrice (hc : 0 < c) (h0 : 0 < g₀) (hg : c*g₀ ≤ g)
    (hβ : ‖β*(g:ℂ)^2‖ ≤ D) (hs : g₀⁻¹ * Real.exp (-(σ/50)*R) ≤ 1)
    (ht : 0 ≤ t) (lt : t ≤ 1) (hT : 0 ≤ T) :
    Real.sqrt (‖-β*(g:ℂ)‖ * (t*(M*discrepancy σ (R/25) M B*T))) ≤
      linearCost D c M B T * Real.exp (-(σ/100)*R) := by
  have hd := (norm_nonneg _).trans hβ
  refine (Real.sqrt_le_sqrt (RatioWords.price hc h0 hg hβ hs ht lt hT)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity),← Real.exp_half,
    show -(σ/50)*R/2 = -(σ/100)*R by ring]
  rfl

def uniform (cell : G → Site m) (loc : I ↪ G) (σ R D c M B T : ℝ) :=
  envelope cell loc σ (linearCost D c M B T * Real.exp (-(σ/100)*R)) (Real.sqrt D)
    (Real.sqrt M) (|M*B| * Real.exp (-(σ/50)*R))

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in
theorem uniform_nn (q : RatioLabel G I) : 0 ≤ uniform cell loc σ R D c M B T q :=
  nn cell loc (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) q

end
end XuGap.RatioSupport
#print axioms XuGap.RatioSupport.linearCost
#print axioms XuGap.RatioSupport.residual
#print axioms XuGap.RatioSupport.linPrice
#print axioms XuGap.RatioSupport.uniform
#print axioms XuGap.RatioSupport.uniform_nn
