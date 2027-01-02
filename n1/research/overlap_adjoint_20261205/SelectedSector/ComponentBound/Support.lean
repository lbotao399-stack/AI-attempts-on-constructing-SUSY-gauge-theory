import ComponentBound.Phase

/-! Count all constituent covers separately. The estimate uses the minimum connected native cover of each support, including wrapped supports. -/
namespace XuGap.ComponentBound
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
open ActualFiniteSU2OverlapU01 (Link)
open Guarded (location directions)
open SeedBudget (projected)
variable {l m r : ℕ} [NeZero l] [NeZero m]
    {Λ I J : Type} [Fintype Λ] [Fintype I] [Fintype J]
    (o : Index) (X : Λ → Finset (Site m)) (A : Finset (Site m))

def footprint (r : ℕ) := ∑ i, coverNumber r (X i)

theorem sites (r : ℕ) :
    (Finset.univ.biUnion X).card ≤ (2*r+1)^4 * footprint X r := by
  rw [footprint,Finset.mul_sum]
  refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨K,_,h,e⟩ := realize r (X i)
  rw [← e,mul_comm]
  exact (Finset.card_le_card h).trans (region_mass K r)

theorem count (o : Index) (q : Finset (Link (l*m)))
    (read : ∀ e ∈ q, projected l m o e ∈ A) :
    (q.card:ℝ) ≤ (l:ℝ)^4*4 * A.card := by
  have e := SeedBudget.counted (SeedBudget.frozen_slots o q) A q
    (fun i hi => ⟨hi,_,read i hi,Finset.mem_singleton_self _⟩)
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using e

theorem joint (r : ℕ) (links : J ↪ Link (l*m)) (order : J × Fin 3 ≃ I)
    (fr : Finset (Link (l*m)))
    (split : ∀ i, links i ∉ fr)
    (used : ∀ i, projected l m o (links i) ∈ Finset.univ.biUnion X)
    (held : ∀ e ∈ fr, projected l m o e ∈ Finset.univ.biUnion X) :
    (Fintype.card I:ℝ)+3*fr.card ≤
      12*(l:ℝ)^4*(2*(r:ℝ)+1)^4*footprint X r := by
  classical
  let s := Finset.univ.map links
  have hu : Disjoint s fr := by
    intro b hb hc e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (hb he)
    exact (split i (hc he)).elim
  have hz := count (Finset.univ.biUnion X) o (s ∪ fr) (by
    intro e he
    rcases Finset.mem_union.mp he with ha|ha
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
      exact used i
    · exact held e ha)
  rw [Finset.card_union_of_disjoint hu,Finset.card_map,Finset.card_univ,Nat.cast_add] at hz
  have cs := Nat.cast_le (α:=ℝ) |>.mpr (sites X r)
  push_cast at cs
  rw [← Fintype.card_congr order,Fintype.card_prod,Fintype.card_fin]
  push_cast
  linarith only [hz,mul_le_mul_of_nonneg_left cs (show (0:ℝ) ≤ (l:ℝ)^4 * 4 by positivity)]

end
end XuGap.ComponentBound
#print axioms XuGap.ComponentBound.footprint
#print axioms XuGap.ComponentBound.sites
#print axioms XuGap.ComponentBound.count
#print axioms XuGap.ComponentBound.joint
