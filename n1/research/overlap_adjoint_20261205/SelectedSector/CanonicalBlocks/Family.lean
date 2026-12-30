import CanonicalBlocks.PhysicalRead
import OccupiedCover.Budget

/-! Charge each raw term once at its own original support before any half contacts. Each comparison branch retains that support and the original real-field argument. -/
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

abbrev branches := Σ i, (xs i).index

def degree (t : branches xs) := ((xs t.1).kept t.2).length

def keys (t : branches xs) : Fin (degree xs t) ↪ Fin N := (xs t.1).numbered e t.2

def coefficient (h : ℝ) (z : Ω) (t : branches xs) :=
  c z t.1 * (xs t.1).factor h t.2

def rawPrice (a : ℕ) (h r : ℝ) (z : Ω) (i : I) :=
  oldPrice old c a z i * (xs i).cost h r

include valid in
theorem raw_anchor (hh : 0 ≤ h) (hr : 0 ≤ r)
    (incoming : ∀ z u (v : Finset I), (∀ i ∈ v, root i = u) →
      ∑ i ∈ v, rawPrice xs c old a h r z i ≤ η) :
    anchorPay (root ∘ Sigma.fst) (old ∘ Sigma.fst) (coefficient xs c h) a r η (degree xs) := by
  classical
  intro z u v same
  let p := v.image Sigma.fst
  have sub : v ⊆ p.sigma (fun i => (Finset.univ : Finset (xs i).index)) :=
    fun t ht => Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ ht,Finset.mem_univ _⟩
  have eq (i) (hi : i ∈ p) : root i = u := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
    exact same t ht
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (pow_nonneg hr _))).trans ?_
  rw [Finset.sum_sigma]
  refine (Finset.sum_le_sum (fun i _ => ?_)).trans (incoming z u p eq)
  simp only [degree,coefficient,Function.comp_apply,norm_mul,rawPrice,oldPrice,mul_assoc]
  rw [← Finset.mul_sum,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((xs i).bound site (valid i) hh hr) (norm_nonneg _)) (Real.exp_pos _).le

include valid in
theorem two_budgets (hh : 0 ≤ h) (hr : 0 ≤ r) (forced : I → Prop)
    (base : ∀ i, root i ∈ old i)
    (regular : ∀ z u (v : Finset I), (∀ i ∈ v, ¬ forced i ∧ root i = u) →
      ∑ i ∈ v, rawPrice xs c old a h r z i ≤ ηr)
    (flagged : ∀ z u (v : Finset I), (∀ i ∈ v, forced i ∧ u ∈ old i) →
      ∑ i ∈ v, rawPrice xs c old a h r z i ≤ ηf) :
    anchorPay (root ∘ Sigma.fst) (old ∘ Sigma.fst) (coefficient xs c h)
      a r (ηr+ηf) (degree xs) := by
  classical
  apply raw_anchor xs c root old site valid hh hr
  intro z u v f
  have one := flagged z u (v.filter forced) fun i hi => by
    obtain ⟨h,t⟩ := Finset.mem_filter.mp hi
    exact ⟨t,(f i h) ▸ base i⟩
  have two := regular z u (v.filter fun i => ¬ forced i) fun i hi => by
    obtain ⟨h,t⟩ := Finset.mem_filter.mp hi
    exact ⟨t,f i h⟩
  have all := add_le_add one two
  rwa [Finset.sum_filter_add_sum_filter_not,add_comm ηf] at all

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.branches
#print axioms XuGap.CanonicalBlocks.degree
#print axioms XuGap.CanonicalBlocks.keys
#print axioms XuGap.CanonicalBlocks.coefficient
#print axioms XuGap.CanonicalBlocks.rawPrice
#print axioms XuGap.CanonicalBlocks.raw_anchor
#print axioms XuGap.CanonicalBlocks.two_budgets
