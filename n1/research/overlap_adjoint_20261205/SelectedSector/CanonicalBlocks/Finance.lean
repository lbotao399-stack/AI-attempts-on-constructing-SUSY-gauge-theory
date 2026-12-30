import CanonicalBlocks.Products
import OccupiedCover.FullPrice

/-! Sum the actual branch and path prices with the sharp half contact. The field for each output may vary separately in the absolute estimate. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open OriginalActualThreeListArgumentMatrices948 GroupedPaths
open SignedRows RetainedPaths OccupiedCover ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 ActualExteriorCoefficientRead851
variable {F Ω Y : Type} [DecidableEq F] {N m a : ℕ} [NeZero m] {α s q h R B : ℝ}
    (x : Raw F (Site m)) (e : Fin N ≃ ActualSlots F)
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    {U : Ω → ActualFiniteSU2OverlapU01.Config m}
    (X : ActualSlots F → ActualFiniteSU2OverlapU01.Site m)
    {Z : Y → ActualFiniteSU2OverlapU01.Site m}
    (D : letter A C k → chains m)
    [Fintype Y] [LinearOrder Y]
    (g : assigned A C k U (X ∘ e) Z a D)
variable (f : ∀ i : x.index, Fin x.fixed.length → List (Fin (x.kept i).length))
    (ok : ∀ i, x.presentation e (anchor ∘ X) i (f i))
variable [Fintype F] (site : F → Site m) (hx : x.valid site)
    (ha : 0 ≤ α) (pr : 0 < R) (cap : R^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B)
    (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1)
    (o : A.cap (s/R^3)) (p : C.cap (B*R^2)) (sq : squareRows C.price q)

omit [NeZero m] [Fintype Y] [LinearOrder Y] in
include hx pr cap hs hb in
theorem Raw.finite_budget (q : ℝ) (v : Finset x.index) :
    ∑ i ∈ v, ‖x.factor h i‖ * (widthCost s q 1 B/R^3)^(x.kept i).length ≤
      x.cost h (widthCost s q 1 B/R^3) := by
  have nn := width_nn pr hs hb q
  exact (Finset.sum_le_univ_sum_of_nonneg (fun i =>
    mul_nonneg (norm_nonneg _) (pow_nonneg nn _))).trans
    (x.bound site hx ((pow_pos pr 3).trans_le cap).le nn)

omit [NeZero m] [LinearOrder Y] in
include hx ha pr cap hs hb cut o p in
theorem Raw.path_cost (q : ℝ) :
    let priceOf := fun v : PhysicalKeys.roster A C k (x.numbered e) (s/R^3) q h =>
      ‖x.factor h v.1‖ * amount A C k (x.numbered e) v
    Summable priceOf ∧ (∑' v, priceOf v) ≤ x.cost h (widthCost s q 1 B/R^3) :=
  aggregate A C k (x.numbered e) ha pr cap hs hb cut o p
    (fun i => ‖x.factor h i‖) (fun _ => norm_nonneg _) (x.finite_budget site hx pr cap hs hb q)

include hx ha pr cap hs hb cut o p sq ok g in
theorem Raw.charged_sum
    (z : PhysicalKeys.roster A C k (x.numbered e) (s/R^3) q h → Finset Y → Ω) :
    let costOf := fun v : PhysicalKeys.roster A C k (x.numbered e) (s/R^3) q h =>
      ∑ y, reserved A C k (x.numbered e v.1) D
        (selection A C k (x.numbered e) v) * ‖x.product e A C k X D f a h v y (z v y)‖
    Summable costOf ∧ (∑' v, costOf v) ≤ x.cost h (widthCost s q 1 B/R^3) := by
  intro costOf
  have hh := (pow_pos pr 3).trans_le cap
  have price := x.path_cost e A C k site hx ha pr cap hs hb cut o p q
  have bd := fun v => x.product_charge e A C k X D g f ok ha hh (div_nonneg hs
    (pow_nonneg pr.le 3)) o sq v (z v)
  have nn (v) : 0 ≤ costOf v :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have sm : Summable costOf := Summable.of_nonneg_of_le nn bd price.1
  exact ⟨sm,(sm.tsum_le_tsum bd price.1).trans price.2⟩

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.Raw.finite_budget
#print axioms XuGap.CanonicalBlocks.Raw.path_cost
#print axioms XuGap.CanonicalBlocks.Raw.charged_sum
