import SeedAffected.Reach

/-! Count assigned coarse rows in a union of balls using only local incidence at their physical sites. Coincident projections have no effect on the upper bound. -/
namespace XuGap.SeedAffected
noncomputable section
open scoped BigOperators

open SeedBudget
variable {Y C I : Type} [PseudoMetricSpace Y] [Fintype Y] [Fintype C]
    {r z : ℝ} {k : ℕ} (g : C → Y) (hv : volume Y)
    (sl : slots Finset.univ (fun q => {g q}) k)

def neighborhood (x : Y) (z : ℝ) := Finset.univ.filter (fun y => dist y x ≤ z)

include hv sl in
theorem in_balls (T : Finset C) (S : Finset I) (x : I → Y) (hz : 0 ≤ z)
    (h : ∀ q ∈ T, ∃ i ∈ S, dist (g q) (x i) ≤ z) :
    (T.card : ℝ) ≤ k*(2*z+1)^4*S.card := by
  classical
  let R := S.biUnion fun i => neighborhood (x i) z
  have e := counted sl R T (by
    intro q hq
    obtain ⟨i,hi,hd⟩ := h q hq
    exact ⟨Finset.mem_univ _,g q,Finset.mem_biUnion.mpr
      ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩,Finset.mem_singleton_self _⟩)
  rw [mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_left
    (union_bound (fun i _ => hv (x i) z hz)) (Nat.cast_nonneg _))

include hv sl in
theorem inner_count (T : Finset C) (S : Finset I) (sites : I → Finset Y) (hr : 1 ≤ r)
    (size : ∀ i, (sites i).card ≤ 4)
    (h : ∀ q ∈ T, ∃ i ∈ S, ∃ y ∈ sites i, dist (g q) y ≤ 2*r) :
    (T.card : ℝ) ≤ (k:ℝ)*4*5^4*r^4*S.card := by
  classical
  have a := in_balls g hv sl T (S.biUnion sites) id (by positivity : 0 ≤ 2*r) (by
    intro q hq
    obtain ⟨i,hi,y,hy,hd⟩ := h q hq
    exact ⟨y,Finset.mem_biUnion.mpr ⟨i,hi,hy⟩,hd⟩)
  have n := SeedReserves.union (s := S) (fun i _ => size i)
  have b : ((S.biUnion sites).card : ℝ) ≤ 4*S.card := by exact_mod_cast n
  refine a.trans (le_trans ?_ (le_of_eq
    (show (k:ℝ)*(5*r)^4*(4*S.card) = k*4*5^4*r^4*S.card by ring)))
  gcongr
  linarith only [hr]

end
end XuGap.SeedAffected
#print axioms XuGap.SeedAffected.neighborhood
#print axioms XuGap.SeedAffected.in_balls
#print axioms XuGap.SeedAffected.inner_count
