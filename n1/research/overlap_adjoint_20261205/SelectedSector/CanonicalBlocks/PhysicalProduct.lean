import CanonicalBlocks.Recovery
import RetainedPaths.KeyCost

/-! A single solved three-list transfer yields both the actual raw signed sum and its simultaneous all-output bound on the original physical labels. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open OriginalActualThreeListArgumentMatrices948 GroupedPaths SignedRows RetainedPaths
open OccupiedCover ActualStoredFaceSelectorPrice851 ActualNativeFaceSelectorBall851
variable {F Ω G Jn : Type} [Fintype F] [DecidableEq F] [Fintype G] [Fintype Jn]
    [LinearOrder (SignedSlot G)] {N m a : ℕ} [NeZero m] {α s q h R B : ℝ}
    (x : Raw F (Site m)) (e : Fin N ≃ ActualSlots F) (k : ℕ)
    {V : Transfer Ω F G Jn} {H : Ω → Matrix (F ⊕ G) Jn ℂ}
    {Rplus J₀ Rminus P₁ : Ω → Matrix F F ℂ}
    (L : physicalLayers α (s/R^3) q V H Rplus J₀ Rminus P₁)
    {U : Ω → ActualFiniteSU2OverlapU01.Config m}
    (X : F → ActualFiniteSU2OverlapU01.Site m)
    {Z : SignedSlot G → ActualFiniteSU2OverlapU01.Site m}

variable (hv : x.valid (anchor ∘ X)) (hi : located (anchor ∘ slotSite X) x.incoming)
    (ha : 0 ≤ α) (pr : 0 < R) (cap : R^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B)
    (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1) (p : L.paired.cap (B*R^2))

include hv hi ha pr cap hs hb cut p in
theorem Raw.full :
    let A := restrictOpen L.opened e.toEmbedding
    let C := restrictPair L.paired e.toEmbedding
    let I := PhysicalKeys.roster A C k (x.numbered e) (s/R^3) q h
    ∀ D, assigned A C k U (slotSite X ∘ e) Z a D →
    ∃ f : ∀ i : x.index, Fin x.fixed.length → List (Fin (x.kept i).length),
      (∀ i, x.presentation e (anchor ∘ slotSite X) i (f i)) ∧
      Countable I ∧
      (∀ z y, HasSum (fun v : I => x.product e A C k (slotSite X) D f a h v y z)
        (x.source V H Rplus J₀ Rminus P₁ h z y)) ∧
      ∀ z : I → Finset (SignedSlot G) → Ω,
        let b := fun v : I => ∑ y, reserved A C k (x.numbered e v.1) D
          (selection A C k (x.numbered e) v) *
          ‖x.product e A C k (slotSite X) D f a h v y (z v y)‖
        Summable b ∧ (∑' v, b v) ≤ x.cost h (widthCost s q 1 B/R^3) := by
  intro A C I D g
  have op : A.cap (s/R^3) := fun i => L.op (e i)
  have cp := restrict_cap L.paired e.toEmbedding p
  have sq := restrict_square L.paired e.toEmbedding L.sq
  obtain ⟨f,ok⟩ := x.exhibit e X hv hi
  refine ⟨f,ok,roster_countable A C k (x.numbered e) ha pr cap hs op cp q,?_,?_⟩
  · intro z y
    rw [x.transfer (anchor ∘ X) hv L e ((pow_pos pr 3).trans_le cap)]
    exact x.product_sum e A C k (slotSite X) D g f ok (anchor ∘ X) hv ha pr cap hs hb cut op cp sq z y
  · exact x.charged_sum e A C k (slotSite X) D g f ok (anchor ∘ X) hv ha pr cap hs hb cut op cp sq

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.Raw.full
