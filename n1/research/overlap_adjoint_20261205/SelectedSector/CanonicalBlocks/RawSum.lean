import CanonicalBlocks.Family
import CanonicalBlocks.PhysicalProduct

/-! Justify the two summations on the same field before applying the owner functional. First collapse the actual send choices, then the finite contact branches. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open OriginalActualThreeListArgumentMatrices948 GroupedPaths SignedRows RetainedPaths
open OccupiedCover ActualStoredFaceSelectorPrice851 ActualNativeFaceSelectorBall851
variable {F Ω I : Type} [Fintype F] [DecidableEq F] {N m a : ℕ} [NeZero m]
    {h r η ηr ηf : ℝ}
    (xs : I → Raw F (Site m)) (e : Fin N ≃ ActualSlots F)
    (c : Ω → I → ℂ) (root : I → Site m) (old : I → Finset (Site m))
    (site : F → Site m) (valid : ∀ i, (xs i).valid site)
variable {G Jn : Type} [Fintype G] [Fintype Jn] [LinearOrder (SignedSlot G)]
    {α s q R B : ℝ} {V : Transfer Ω F G Jn} {H : Ω → Matrix (F ⊕ G) Jn ℂ}
    {Rplus J₀ Rminus P₁ : Ω → Matrix F F ℂ}
    (L : physicalLayers α (s/R^3) q V H Rplus J₀ Rminus P₁) (k : ℕ)
    (ha : 0 ≤ α) (pr : 0 < R) (cap : R^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B)
    (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1) (p : L.paired.cap (B*R^2))
    (pay : anchorPay (root ∘ Sigma.fst) (old ∘ Sigma.fst) (coefficient xs c h)
      a (widthCost s q 1 B/R^3) η (degree xs))

include valid ha pr cap hs hb cut p pay in
theorem original_sum (z : Ω) (y : Finset (SignedSlot G)) :
    let A := restrictOpen L.opened e.toEmbedding
    let C := restrictPair L.paired e.toEmbedding
    let read := fun t : branches xs =>
      coefficient xs c h z t * wordRead (A.read z) (C.read z) (keys xs e t) h y
    let terms := fun i => c z i * (xs i).source V H Rplus J₀ Rminus P₁ h z y
    Summable read ∧ HasSum terms (∑' t, read t) := by
  intro A C read terms
  have op : A.cap (s/R^3) := fun i => L.op (e i)
  have cp := restrict_cap L.paired e.toEmbedding p
  have sq := restrict_square L.paired e.toEmbedding L.sq
  have price := full_price _ _ _ (width_nn pr hs hb q) pay
  have all := total A C k (keys xs e) (coefficient xs c h) ha pr cap hs hb cut op cp sq price z y
  have hh := (pow_pos pr 3).trans_le cap
  have sum : HasSum read (∑' t, read t) := by
    apply all.sigma
    intro t
    exact (independent_sum A C k (keys xs e t) ha hh zero_le_one (div_nonneg hs
      (pow_nonneg pr.le 3)) op cp sq z y).mul_left (coefficient xs c h z t)
  refine ⟨sum.summable,sum.sigma ?_⟩
  intro i
  have eq : ∑ j : (xs i).index, read ⟨i,j⟩ = terms i := by
    unfold terms
    rw [(xs i).transfer site (valid i) L e hh,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [read,coefficient,keys]
    rw [mul_assoc]
    rfl
  exact eq ▸ hasSum_fintype (fun j => read ⟨i,j⟩)

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.original_sum
