import ComponentBound.Growth

/-! The number of eligible distinct three-colour events is bounded by physical support. It does not count paths or read multiplicities. -/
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

open Guarded (Record guards)
variable [DecidableEq J] {d : ℕ} {Query : Type}

def blocks (l : ℕ) (r : ℝ) := 4*(l:ℝ)^4*(2*r+1)^4

omit [NeZero l] [NeZero m] in
theorem poly {r y : ℝ} (l : ℕ) (hy : 1 ≤ y) (hr : 0 ≤ r) (h : r ≤ 2*y^2) :
    blocks l r ≤ 4*(l:ℝ)^4*5^4*y^8 := by
  unfold blocks
  rw [mul_assoc _ ((5:ℝ)^4),show (5:ℝ)^4*y^8 = (5*y^2)^4 by ring]
  gcongr
  nlinarith

theorem counted (r : ℕ) (links : J ↪ Link (l*m))
    (used : ∀ i, projected l m o (links i) ∈ Finset.univ.biUnion X)
    (rows : Fin d → Record Query J) (sel : Finset J) :
    ((guards rows \ sel).card:ℝ) ≤ blocks l r * footprint X r := by
  have h := count (Finset.univ.biUnion X) o (Finset.univ.map links) (by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    exact used i)
  rw [Finset.card_map,Finset.card_univ] at h
  have a := Nat.cast_le (α:=ℝ) |>.mpr (sites X r)
  push_cast at a
  refine ((Nat.cast_le.mpr (Finset.card_le_univ _)).trans h).trans ?_
  refine (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (l:ℝ)^4*4)).trans_eq ?_
  unfold blocks
  ring

end
end XuGap.ComponentBound
#print axioms XuGap.ComponentBound.blocks
#print axioms XuGap.ComponentBound.poly
#print axioms XuGap.ComponentBound.counted
