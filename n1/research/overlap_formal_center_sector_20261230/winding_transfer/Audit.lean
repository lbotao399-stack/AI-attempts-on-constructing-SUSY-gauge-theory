import Root
import Ownership

namespace WindingTests
open WindingCover WindingRoot WindingTail

private def one : Record := ⟨[[8,0,1]],1,4⟩
private def two : Record := ⟨[[10,11,0],[1,2,3]],1,16⟩
private def via (x y : Nat) : Nat → Nat
  | 0 => x
  | 1 => 0
  | _ => y

-- Disconnected support {8,1}. Only its covering box contains 0.
theorem seam : Valid 9 1 3 2 1 one := by
  refine ⟨by decide, ?_, Or.inr ⟨8,1,[8,1],?_,?_,by decide,by decide,by decide⟩⟩
  · simp [one]
  · simp [one]
  · intro p hp q hq
    simp [one] at hp hq
    refine ⟨2, via p q, rfl, rfl, ?_, ?_⟩
    · intro j hj
      have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases h with rfl | rfl | rfl <;> simp [via, one] <;> omega
    · intro j hj
      have h : j = 0 ∨ j = 1 := by omega
      rcases h with rfl | rfl <;> simp [via, adjacent] <;> omega

theorem wrap : Valid 12 1 2 2 1 two := by
  refine ⟨by decide, ?_, Or.inl ⟨5, fun j => 10+j, by decide, ?_, ?_⟩⟩
  · simp [two]
  · intro j hj; exact Nat.le_refl _
  · intro j hj
    have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- Saturated finite geometric inequality at the lower comparison factor L = 4.
private def e : Nat → Nat | 0 => 6 | 1 => 1 | _ => 0
theorem tight :
    loss 2 1 * 6 ≤ 2*16 ∧ 2^2 * (loss 2 1 * 6) + 2*16 ≤ 2^2 * (2*16) := by
  apply fromRatios 4 2 2 1 16 0 2 (fun j => 2^j) (fun _ => 1) e (fun _ => 16)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro j _ hj
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl <;> decide

example : 2^2 * (loss 2 1 * 6) + 2*16 = 2^2 * (2*16) := by decide
example : (cycleDist 9 8 1 = 2) ∧ (rotate 12 10 0 = 2) := by decide
-- Without scale growth, e = [3,1,0], A=4, K=2, B=2, m=[1,1,1]
-- obeys both cleared one-step inequalities but breaks the target bound.
example : loss 2 1 * 3 ≤ loss 2 1 * (2*1) + 4 ∧
    loss 2 1 * 1 ≤ loss 2 1 * (2*0) + 4 ∧ 2*4 < loss 2 1 * 3 := by decide
-- One projected record plus a separate image allowance at the first root.
-- The second step uses only its image allowance.
theorem end_to_end :
    loss 2 2 * 24 ≤ 2*256 ∧ 2^2 * (loss 2 2 * 24) + 2*256 ≤ 2^2 * (2*256) := by
  apply anchored 4 2 8 2 1 2 256 0 2 (fun j => 12*2^j) (fun _ => 1)
    (fun j => if j = 0 then 24 else if j = 1 then 1 else 0)
    (fun j => if j = 0 then 240 else 256) (fun j => if j = 0 then [two] else [])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  intro j _ hj
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl
  · refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
    simpa using wrap
  · refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
    simp
-- A weaker spare exponent pays only one unit for two projected boxes.
example : Valid 12 1 2 2 2 ⟨two.boxes,1,4⟩ := ⟨by decide, wrap.2⟩
example : exponent 12 1 2 2 = 1 := by decide
end WindingTests
#print axioms WindingTail.loss
#print axioms WindingTail.load
#print axioms WindingTail.absorption
#print axioms WindingTail.oneStep
#print axioms WindingTail.guarded
#print axioms WindingTail.transfer
#print axioms WindingTail.floor_double
#print axioms WindingTail.gapFromStart
#print axioms WindingTail.fromRatios
#print axioms WindingCover.coverRange
#print axioms WindingCover.capacity
#print axioms WindingCover.rotate
#print axioms WindingCover.rotate_offset
#print axioms WindingCover.covered_run
#print axioms WindingCover.hit
#print axioms WindingCover.pathCover
#print axioms WindingCover.diameter
#print axioms WindingCover.cycleDist
#print axioms WindingCover.adjacent
#print axioms WindingCover.distanceStep
#print axioms WindingCover.Joins
#print axioms WindingCover.Connected
#print axioms WindingCover.joinCost
#print axioms WindingCover.connectedDiameter
#print axioms WindingRoot.Record
#print axioms WindingRoot.Valid
#print axioms WindingRoot.exponent
#print axioms WindingRoot.charge
#print axioms WindingRoot.sum_charge
#print axioms WindingRoot.anchored
#print axioms WindingTests.seam
#print axioms WindingTests.wrap
#print axioms WindingTests.tight
#print axioms WindingTests.end_to_end
#print axioms FlagHalo.Packing
#print axioms FlagHalo.Chain
#print axioms FlagHalo.endpoint
#print axioms FlagHalo.mono
#print axioms FlagHalo.exactOn
#print axioms FlagHalo.oneOwner
#print axioms FlagHalo.localCluster
#print axioms FlagHalo.refined
#print axioms FlagHalo.allReads
#print axioms FlagHalo.merge
#print axioms FlagHalo.frameChange
