import CanonicalBlocks.Presentation
import PhysicalKeys.Paid
import PhysicalKeys.Reading

/-! Use the genuine intersection components after the physical sends have been chosen. The base supports refer to the original raw regions even on branches with no survivors. -/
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

def Raw.product (a : ℕ) (h : ℝ)
    (v : PhysicalKeys.roster A C k (x.numbered e) s q h) (y : Finset Y) (z : Ω) :=
  x.factor h v.1 * actualOutputCoefficient y
    (assembled A C k (x.numbered e v.1) (f v.1) x.fixed.get (List.finRange x.fixed.length)
      (X ∘ e) a D h (selection A C k (x.numbered e) v) z)

include ok g in
theorem Raw.product_eq (hh : 0 < h) (v : PhysicalKeys.roster A C k (x.numbered e) s q h)
    (y : Finset Y) (z : Ω) :
    x.product e A C k X D f a h v y z =
      payload A C k (x.numbered e) (fun _ => x.factor h) v y z := by
  rw [Raw.product,assembled_coeff A C k _ _ _ _ (ok v.1).1 (ok v.1).2.1 g hh]
  rfl

include ok g in
theorem Raw.product_charge (ha : 0 ≤ α) (hh : 0 < h) (hs : 0 ≤ s) (o : A.cap s)
    (sq : squareRows C.price q)
    (v : PhysicalKeys.roster A C k (x.numbered e) s q h) (z : Finset Y → Ω) :
    (∑ y, reserved A C k (x.numbered e v.1) D (selection A C k (x.numbered e) v) *
      ‖x.product e A C k X D f a h v y (z y)‖) ≤
      ‖x.factor h v.1‖ * amount A C k (x.numbered e) v := by
  let t := selection A C k (x.numbered e) v
  have bd := charged_product A C k (x.numbered e v.1) (f v.1) x.fixed.get
    (List.finRange x.fixed.length) (ok v.1).1 (ok v.1).2.1 g ha hh hs o sq t z
  rw [← factor_price A C k _ _ _ (ok v.1).1] at bd
  simp only [Raw.product,norm_mul,mul_left_comm (reserved _ _ _ _ _ _) ‖x.factor h v.1‖]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left bd (norm_nonneg _)

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.Raw.product
#print axioms XuGap.CanonicalBlocks.Raw.product_eq
#print axioms XuGap.CanonicalBlocks.Raw.product_charge
