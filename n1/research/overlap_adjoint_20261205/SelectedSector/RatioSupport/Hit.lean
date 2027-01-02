import RatioSupport.Marked

/-! A hit at any intermediate position, or anywhere in its halo, is paid by the start and the full ordered jumps. -/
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
variable (loc : I ↪ G) (p : RatioLabel G I → ℝ)

def hit (cell : G → Site m) (H r : ℕ) (loc : I ↪ G) (y : Site m)
    (α : ℝ) (p : RatioLabel G I → ℝ) (q : RatioLabel G I) : ℝ :=
  if y ∈ support cell H r loc q then
    Real.exp (α * coverNumber r (support cell H r loc q)) * p q else 0

theorem hit_nn (hp : ∀ q, 0 ≤ p q) (q : RatioLabel G I) : 0 ≤ hit cell H r loc y α p q := by
  unfold hit
  split
  · exact mul_nonneg (Real.exp_nonneg _) (hp _)
  exact le_rfl

theorem principal (hp : ∀ q, 0 ≤ p q) (ha : 0 ≤ α) (ht : 0 ≤ τ) (hr : 0 < r)
    (large : α ≤ (σ/4-τ) * r) (q : RatioLabel G I) :
    hit cell H r loc y α p q ≤
      Real.exp (τ*H*r) * (Real.exp (-τ*nativeSupDist y (cell (loc (start q)))) *
        marked cell (α*tilesPerRead H) σ loc p q) := by
  unfold hit
  split
  next h =>
    rw [support,decompose] at h
    have w := budget cell ha ht hr large h
    rw [support,decompose,marked,walk,← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [w])) (hp q)
  exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (marked_nn cell loc p hp q))

end
end XuGap.RatioSupport
#print axioms XuGap.RatioSupport.hit
#print axioms XuGap.RatioSupport.hit_nn
#print axioms XuGap.RatioSupport.principal
