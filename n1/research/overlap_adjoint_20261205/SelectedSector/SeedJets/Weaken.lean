import SeedJets.Discount

/-! The full H200, H300 and H304 label cost is now paid. The residual factor may contain the actual connected support, length and transfer weights. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open SeedBudget
open ActualFiniteSU2OverlapU01
open ActualStoredFaceSelectorPrice851 (anchor)
open ActualNativeFaceSelectorBall851 (nativeSupDist Index)
open AxialCopies (bad incident cell)
open PatchGap (Plaquette)
open PhysicalWindows (liveLinks)
open NativeSchwartz
variable {l m : ℕ} [NeZero l] [NeZero m] {V : Config m} {δ r t : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)}
    {tree : Finset (Link (l*m))}
open Filter Topology WickJets
open ActualEnergyOccurrence851 ActualSelectedEnergyRoster851
open ActualGeneratedComponentIntegrated851 ActualGeneratedMandatorySplit851
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := torus m
variable {F B C K A H : Type} [Fintype H] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] (d : Anchors m F B C K A H)
    {nf nb nc nk na : ℕ}
local notation "G" => geometry l V δ fine block tree r d
open KernelJets (ownerRate expense expense_one energy)
open GroupedPaths (ownerProduct)
variable {N q : ℕ} {β : ℂ} {p : Comparison} {g₀ g M L c Z : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
    {ι : Type} [Fintype ι] {domain : Set (ι → ℝ)} {f : domain → E → ℂ}
    (h : LocalRows d nf nb nc nk na) (b : Band p g₀ g r t β)
    (hN : 1 ≤ N) (hc : 0 < c) (hZ : 0 ≤ Z) (hL : 0 ≤ L)
    (bound : L ≤ M*(1/g)^q*Z)
    (delay : ∀ n : ℕ, price 4 (multiplicity l (Fintype.card H) nf nb nc nk na) r * n *
      (expense N Complex.exp 0*M*(1/g)^q) ≤ Real.exp (β.re*(c/(2*N))*t^2/2*n))

include h b hZ hL bound delay in
theorem rate_bound :
    ownerRate G N L ≤
      Real.exp (β.re*(c/(2*N))*t^2/2*Fintype.card (Seeds l V δ fine block))*Z := by
  have he := zero_le_one.trans (expense_one N Complex.exp 0)
  have hr := b.radius
  refine (total_rate (V := V) (δ := δ) (fine := fine) (block := block) (tree := tree)
    d h hr N hL).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound he)
    (by unfold price; positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (delay _) hZ)
  exact le_of_eq (by ring)

include h b hN hc hZ hL bound delay in
theorem weaken (v : KernelJets.Variation N u (ownerRate G N L)
    (fun _ => ownerProduct G β c t) f) :
    KernelJets.Variation N u Z (fun _ => Real.exp (-p.δ*c*(t/g)^2*
      (fine.card + (block.card + ((bad V δ).card:ℝ)))/4)) f := by
  have he := b.positive
  refine trade v hZ (by positivity)
    (rate_bound d h b hZ hL bound delay) ?_
  intro z
  rw [price_exact]
  have q' := discount b hc N hN (Fintype.card (Seeds l V δ fine block))
  rw [seed_count] at q' ⊢
  push_cast at q'
  push_cast
  exact q'

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.rate_bound
#print axioms XuGap.SeedJets.weaken
