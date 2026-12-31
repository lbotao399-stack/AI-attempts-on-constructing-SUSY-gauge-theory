import SectorGap.ContactShift
import XuGap.ActualU1WilsonFrameU01

/-! # Two nearest-neighbor steps on a periodic grid

For at least three sites in each direction, a two-step return is a
backtrack. Both orders cancel their links and their seam factors by
unitarity. A two-site winding is deliberately excluded here.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
open LatticeMove
namespace SectorGap.LocalOrder
variable {n : ℕ} [NeZero n]

theorem moved_coord (hn : 2 ≤ n) (x : Site n) (μ : Fin 4) :
    coord (advance x μ) μ ≠ coord x μ := by
  intro k
  apply moves hn x μ
  apply site_ext
  intro ν
  by_cases h : ν = μ
  · exact h.symm ▸ k
  rw [coord_advance,if_neg h]

theorem no_double (hn : 3 ≤ n) (x : Site n) (μ : Fin 4) :
    advance (advance x μ) μ ≠ x := by
  intro e
  have q := congrArg (fun t => coord t μ) e
  change coord (advance (advance x μ) μ) μ = coord x μ at q
  rw [coord_advance,if_pos rfl,coord_advance,if_pos rfl,add_assoc] at q
  have h : (1 : Fin n) + 1 = 0 := add_left_cancel (q.trans (add_zero _).symm)
  have g := congrArg Fin.val h
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n by omega),
    Nat.mod_eq_of_lt (show 1+1 < n from hn),Fin.val_zero] at g
  omega

theorem step {U : Config n} {μ : Fin 4} {i j : Slot n}
    (h : shift U μ i j ≠ 0) : j.1 = advance i.1 μ := by
  by_contra k
  exact h (by simp [shift,k])

theorem reverse_step {U : Config n} {μ : Fin 4} {i j : Slot n}
    (h : star (shift U μ) i j ≠ 0) : i.1 = advance j.1 μ := by
  apply step (U := U) (i := j) (j := i)
  intro z
  exact h (by rw [Matrix.star_apply,z,star_zero])

theorem either_step {U : Config n} {μ : Fin 4} {i j : Slot n}
    (h : wilsonDiff U μ i j ≠ 0) :
    j.1 = advance i.1 μ ∨ i.1 = advance j.1 μ := by
  by_cases z : shift U μ i j = 0
  · right
    apply reverse_step (U := U) (i := i) (j := j)
    intro w
    exact h (by rw [wilsonDiff,Matrix.smul_apply,Matrix.sub_apply,z,w,sub_zero,smul_zero])
  exact Or.inl (step z)

theorem crossed (hn : 2 ≤ n) (U : Config n) {μ ν : Fin 4} (d : μ ≠ ν)
    (i j : Slot n) (s : j.1 = i.1) :
    (wilsonDiff U μ * wilsonDiff U ν) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases u : wilsonDiff U μ i k = 0
  · rw [u,zero_mul]
  by_cases v : wilsonDiff U ν k j = 0
  · rw [v,mul_zero]
  have e : coord k.1 μ = coord i.1 μ := by
    rw [← s]
    rcases either_step v with h|h
    · rw [h,coord_advance,if_neg d]
    rw [h,coord_advance,if_neg d]
  rcases either_step u with h|h
  · exact (moved_coord hn i.1 μ (by rwa [h] at e)).elim
  exact (moved_coord hn k.1 μ (by rw [h] at e; exact e.symm)).elim

theorem twice_shift (hn : 3 ≤ n) (U : Config n) (μ : Fin 4)
    (i j : Slot n) (s : j.1 = i.1) :
    (shift U μ * shift U μ) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases u : shift U μ i k = 0
  · rw [u,zero_mul]
  by_cases v : shift U μ k j = 0
  · rw [v,mul_zero]
  exact (no_double hn i.1 μ (by rw [← step u,← step v,s])).elim

theorem backtrack (hn : 3 ≤ n) (U : Config n) (μ : Fin 4)
    (i j : Slot n) (s : j.1 = i.1) :
    (wilsonDiff U μ * wilsonDiff U μ) i j = -(1/2:ℂ) * (1 : Op n) i j := by
  have h : (star (shift U μ) * star (shift U μ)) i j = 0 := by
    rw [← star_mul,Matrix.star_apply,twice_shift hn U μ j i s.symm,star_zero]
  rw [wilsonDiff,smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,mul_sub,
    actual_shift_unitaryR,actual_shift_unitaryL]
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,twice_shift hn U μ i j s,h]
  ring

end SectorGap.LocalOrder

#print axioms SectorGap.LocalOrder.moved_coord
#print axioms SectorGap.LocalOrder.no_double
#print axioms SectorGap.LocalOrder.step
#print axioms SectorGap.LocalOrder.reverse_step
#print axioms SectorGap.LocalOrder.either_step
#print axioms SectorGap.LocalOrder.crossed
#print axioms SectorGap.LocalOrder.twice_shift
#print axioms SectorGap.LocalOrder.backtrack
