import CanonicalBlocks.Finance
import SignedRows.LocalArguments

/-! The actual countable sum of charged exterior products recovers the raw coefficient at the specified field. The geometric assignment and the signed matrix reading use the same path labels. -/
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

include hx ha pr cap hs hb cut o p sq ok g in
theorem Raw.product_sum (z : Ω) (y : Finset Y) :
    HasSum (fun v : PhysicalKeys.roster A C k (x.numbered e) (s/R^3) q h =>
      x.product e A C k X D f a h v y z)
    (∑ i, x.factor h i * wordRead (A.read z) (C.read z) (x.numbered e i) h y) := by
  have sum := total A C k (x.numbered e) (fun _ => x.factor h) ha pr cap hs hb cut o p sq
    (fun _ => x.finite_budget site hx pr cap hs hb q) z y
  rw [tsum_fintype] at sum
  exact sum.congr_fun fun v => x.product_eq e A C k X D g f ok ((pow_pos pr 3).trans_le cap) v y z

omit [DecidableEq F] [NeZero m] [Fintype F] in
theorem mode_anchor (X₀ : F → ActualFiniteSU2OverlapU01.Site m) (t : F × Bool) :
    (anchor ∘ slotSite X₀) (inject F t) = anchor (X₀ t.1) := by
  rcases t with ⟨i,b⟩
  cases b <;> rfl

omit [NeZero m] [Fintype F] in
theorem Raw.exhibit (X₀ : F → ActualFiniteSU2OverlapU01.Site m)
    (hv : x.valid (anchor ∘ X₀)) (hi : located (anchor ∘ slotSite X₀) x.incoming) :
    ∃ t : ∀ i : x.index, Fin x.fixed.length → List (Fin (x.kept i).length), ∀ i, x.presentation e (anchor ∘ slotSite X₀) i (t i) := by
  exact Classical.axiomOfChoice (x.present e (anchor ∘ slotSite X₀) · (anchor ∘ X₀) hv hi
    (mode_anchor X₀))

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.Raw.product_sum
#print axioms XuGap.CanonicalBlocks.mode_anchor
#print axioms XuGap.CanonicalBlocks.Raw.exhibit
