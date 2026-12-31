import BoundaryWords.Leibniz
import BoundaryWords.Alternation

/-! The normalized physical word changes by less than any prescribed power of the lattice spacing under a common half-step translation. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords ThermalWords
variable {tr : Trajectory} {μ : Fin 4} {i N k j d : ℕ}
variable {x v : E4} {φ ψ : Test} {r a : ℝ}
variable {γ : List (Fin 4)} {T : Finset (List (Fin 4))}
variable {M : ℕ → ℝ} {D : Notes tr} {z : Constants}
variable {K : Label → ℕ} {V : Label} {w p q : Word}
variable {A B L : SeriesWord} {u : ShiftedMark} {b e : ℕ}
variable {δ : ℝ}

theorem absorb_power (tr : Trajectory) (b l N : ℕ) {C : ℝ}
    (h : C ≤ scale tr N) :
    C * (scale tr N ^ b * tr.a N ^ (b + (l+1))) ≤ tr.a N ^ l := by
  have a := tr.a_pos N
  have q := scale_pos tr N
  apply (mul_le_mul_of_nonneg_right h (by positivity)).trans
  rw [pow_add,← mul_assoc ((scale tr N)^b),← mul_pow,scale,
    inv_mul_cancel₀ a.ne',one_pow,one_mul,pow_succ',← mul_assoc,inv_mul_cancel₀ a.ne',one_mul]

theorem fast_move (v : Conventions D) (p : NumberData D z)
    (c : WordSize D i μ K b) (hd : 0 < δ) (h : Inside tr i δ w) (l : ℕ) :
    ∀ᶠ N in atTop, ‖wordO D.R D.z i N w -
      wordO D.R D.z i N (shiftList (PairedWords.delta tr μ N) w)‖ ≤ tr.a N ^ l := by
  let t := b + costOf K (original w)
  obtain ⟨C,_,q⟩ := all_gains v c (t+l+1) (original w)
  filter_upwards [q,(same_parity p μ hd h).bound (t+l) 0,scale_ge tr C] with N f a g
  have e := (a.trans (f 0))
  rw [zero_depth,Nat.zero_add,show t+l+1 = t+(l+1) by omega] at e
  have d := e.trans (absorb_power tr t l N g)
  rw [norm_sub_rev]
  have u : shiftList 0 w = w := by
    have j : shiftM 0 = id := by
      funext p
      refine Prod.ext ?_ ?_
      · rfl
      ext x
      change p.2 (x - 0) = p.2 x
      rw [sub_zero]
    rw [shiftList,j,List.map_id]
  simpa only [firstDiff,readingAt,shifted_original,Nat.zero_add,zero_smul,one_smul,u] using d

#print axioms BoundaryWords.absorb_power
#print axioms BoundaryWords.fast_move

end BoundaryWords
end
