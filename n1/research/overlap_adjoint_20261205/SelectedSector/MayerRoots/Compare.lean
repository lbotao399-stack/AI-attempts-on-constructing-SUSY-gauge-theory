import MayerRoots.Transfer

/-! The same comparison applies to the connected site sum and to selections attached to a given region. The root is required to lie in the priced set. -/
namespace XuGap.MayerRoots
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
open RatioGas (Control volume Bounds attached anchored pointed)
open MayerDerivatives (cost speed)
open SourceWeights (moment)
open scoped Classical
variable {m : ℕ} [NeZero m] {J : Type} {n P N r : ℕ} {o : Site m}
    {A : J → Finset (Site m)} {S : Finset (Site m)} {v : Finset J}
    {α C L : ℝ} {p a : J → ℝ}
variable {f : Finset J → ℝ} (hf : ∀ v, 0 ≤ f v)
    (hp : ∀ i, 0 ≤ p i) (hc : 0 ≤ C) (le : n ≤ N)
    (e : ∀ i, 0 ≤ a i ∧ ∃ x ∈ A i, a i ≤ cost N*(1+(nativeSupDist x o:ℝ))^P)
    (maj : ∀ v, f v ≤ C * ((∑ i ∈ v, a i)^n * ∏ i ∈ v, p i))

include hp hc le e maj in
theorem compare (r : ℕ) (α : ℝ) (ho : o ∈ S) (u : v.biUnion A ⊆ S) :
    f v * Real.exp (α*coverNumber r S) ≤
      C * loss N P r * ((∏ i ∈ v, (2^N*p i)) * Real.exp ((α+1)*coverNumber r S)) := by
  have t : (∑ i ∈ v, a i)^n ≤ loss N P r * Real.exp (coverNumber r S) * (2^N)^v.card := by
    refine transfer le (fun i _ => (e i).1) ?_
    intro i hi
    obtain ⟨x,hx,g⟩ := (e i).2
    exact g.trans (mul_le_mul_of_nonneg_left (transport
      (u (Finset.mem_biUnion.mpr ⟨i,hi,hx⟩)) ho r P) (zero_le_one.trans (MayerDerivatives.one _)))
  refine (mul_le_mul_of_nonneg_right ((maj v).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right t (Finset.prod_nonneg fun i _ => hp i)) hc)) (Real.exp_nonneg _)).trans_eq ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,add_mul,one_mul,Real.exp_add]
  ring

include hp hc le e maj in
theorem anchor (r : ℕ) (α : ℝ) (ho : o ∈ S) (d : ℕ) (v : Finset J) :
    anchored A S r f α d v ≤ C * loss N P r *
      anchored A S r (fun w => ∏ i ∈ w, (2^N*p i)) (α+1) d v := by
  unfold anchored
  split
  · exact compare hp hc le e maj r α (Finset.mem_union_left _ ho) Finset.subset_union_right
  simp

include hp hc le e maj in
theorem point (r : ℕ) (α : ℝ) (d : ℕ) (v : Finset J) :
    pointed A o r f α d v ≤ C * loss N P r *
      pointed A o r (fun w => ∏ i ∈ w, (2^N*p i)) (α+1) d v := by
  unfold pointed
  split
  next h =>
    have n := Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) h.2)
    have u := ((RatioGas.connected A o).mp ⟨n,h.1⟩).1
    exact compare hp hc le e maj r α (Finset.mem_biUnion.mpr u) (Finset.Subset.refl _)
  simp

end
end XuGap.MayerRoots
#print axioms XuGap.MayerRoots.compare
#print axioms XuGap.MayerRoots.anchor
#print axioms XuGap.MayerRoots.point
