import RatioSupport.Anchor

/-! Prescribed-site estimate uniform over all finite injections and their maximal path lengths. -/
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
variable [Fintype I] [DecidableEq I] [Fintype Γ] (lab : Γ ↪ RatioLabel G I)
    {S P : ℝ}

theorem selected (hp : ∀ q, 0 ≤ p q) (ha : 0 ≤ α) (ht : 0 ≤ τ) (hr : 0 < r)
    (large : α ≤ (σ/4-τ) * r) (pp : 0 ≤ P)
    (cap : ∀ i, (∑ γ, endpointMult (ratioEndpoints (lab γ)) i *
      marked cell (α*tilesPerRead H) σ loc p (lab γ)) ≤ P)
    (vol : (∑ i, Real.exp (-τ*nativeSupDist y (cell (loc i)))) ≤ S) :
    (∑ γ, hit cell H r loc y α p (lab γ)) ≤ Real.exp (τ*H*r) * (S * P) := by
  have w := Finset.sum_le_sum (s:=Finset.univ) fun γ _ =>
    principal (H:=H) (y:=y) cell loc p hp ha ht hr large (lab γ)
  rw [← Finset.mul_sum] at w
  refine w.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
  exact (distribute _ lab _ (fun _ => Real.exp_nonneg _) (marked_nn cell loc p hp) cap).trans
    (mul_le_mul_of_nonneg_right vol pp)

theorem all (hp : ∀ q, 0 ≤ p q) (ha : 0 ≤ α) (ht : 0 ≤ τ) (hr : 0 < r)
    (large : α ≤ (σ/4-τ) * r) (pp : 0 ≤ P)
    (cap : ∀ {J : Type} [Fintype J] (f : J ↪ RatioLabel G I) (i : I),
      (∑ γ, endpointMult (ratioEndpoints (f γ)) i *
        marked cell (α*tilesPerRead H) σ loc p (f γ)) ≤ P)
    (vol : (∑ i, Real.exp (-τ*nativeSupDist y (cell (loc i)))) ≤ S) :
    Summable (hit cell H r loc y α p) ∧
      (∑' q, hit cell H r loc y α p q) ≤ Real.exp (τ*H*r) * (S * P) := by
  have w (v : Finset (RatioLabel G I)) :
      (∑ q ∈ v, hit cell H r loc y α p q) ≤ Real.exp (τ*H*r) * (S * P) := by
    rw [← Finset.sum_coe_sort v]
    let f : v ↪ RatioLabel G I := Function.Embedding.subtype (· ∈ v)
    exact selected cell loc p f hp ha ht hr large pp (cap f) vol
  have s := summable_of_sum_le (hit_nn cell loc p hp) w
  exact ⟨s,s.tsum_le_of_sum_le w⟩

end
end XuGap.RatioSupport
#print axioms XuGap.RatioSupport.selected
#print axioms XuGap.RatioSupport.all
