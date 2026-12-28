import XuGap.NativeCommonCutoffSchedule947
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
namespace XuGap.NativeCommonResidue947
noncomputable section
open scoped BigOperators

variable (D:ℕ→Prop) (k entry exitDelay bound:ℕ→ℕ) (hk:∀j,0<k j)
variable (S0:PlateauState D (k 0))

def plateauLength (j:ℕ):ℕ:=
  Classical.choose (next_whole_steps D k entry exitDelay bound hk S0 j)

def cutoffWithin (j:ℕ):ℕ:=
  Classical.choose (cutoff_whole_steps D k entry exitDelay bound hk S0 j)

theorem exact_plateau_length (j:ℕ):
    (states D k entry exitDelay bound hk S0 (j+1)).start=
      (states D k entry exitDelay bound hk S0 j).start+k j*plateauLength D k entry exitDelay bound hk S0 j:=
  Classical.choose_spec (next_whole_steps D k entry exitDelay bound hk S0 j)

theorem exact_cutoff_within (j:ℕ):
    chosenCutoff D k entry exitDelay bound hk S0 j=
      (states D k entry exitDelay bound hk S0 j).start+k j*cutoffWithin D k entry exitDelay bound hk S0 j:=
  Classical.choose_spec (cutoff_whole_steps D k entry exitDelay bound hk S0 j)

/-- The selected cutoff is strictly interior to its actual
plateau (outside the supplied entrance/exit margins). -/
theorem cutoff_interior (j:ℕ):
    0<cutoffWithin D k entry exitDelay bound hk S0 j ∧
      cutoffWithin D k entry exitDelay bound hk S0 j<plateauLength D k entry exitDelay bound hk S0 j:=by
  let S:=states D k entry exitDelay bound hk S0 j
  let P:=chosenAdvance D k entry exitDelay bound hk j S
  have h1:=P.cutoff_inside
  have h2:=P.next_after
  have hmc:=exact_cutoff_within D k entry exitDelay bound hk S0 j
  have hmp:=exact_plateau_length D k entry exitDelay bound hk S0 j
  change P.cutoff=S.start+k j*cutoffWithin D k entry exitDelay bound hk S0 j at hmc
  change P.next.start=S.start+k j*plateauLength D k entry exitDelay bound hk S0 j at hmp
  constructor
  · by_contra hn
    have hz:cutoffWithin D k entry exitDelay bound hk S0 j=0:=by omega
    simp only [hz,Nat.mul_zero,Nat.add_zero] at hmc
    omega
  · by_contra hn
    have hle:plateauLength D k entry exitDelay bound hk S0 j≤cutoffWithin D k entry exitDelay bound hk S0 j:=le_of_not_gt hn
    have hh:=Nat.mul_le_mul_left (k j) hle
    omega

def newDepth (j:ℕ):ℕ:=
  (∑i∈Finset.range j,plateauLength D k entry exitDelay bound hk S0 i)+
    cutoffWithin D k entry exitDelay bound hk S0 j

/-- New selected depths also diverge: each selected cutoff is
strictly before the next completed plateau. -/
theorem newDepth_strict :StrictMono (newDepth D k entry exitDelay bound hk S0):=by
  apply strictMono_nat_of_lt_succ
  intro j
  unfold newDepth
  rw [Finset.sum_range_succ]
  have h:=cutoff_interior D k entry exitDelay bound hk S0 j
  omega

/-- Original depth (4) is the initial original level plus the
sum of actual old-level advances of completed plateaus. -/
theorem matched_depth (j:ℕ):
    (states D k entry exitDelay bound hk S0 j).start=
      S0.start+∑i∈Finset.range j,k i*plateauLength D k entry exitDelay bound hk S0 i:=by
  induction j with
  | zero=>simp [states]
  | succ j ih=>
    rw [exact_plateau_length,Finset.sum_range_succ,ih]
    omega

theorem cutoff_depth (j:ℕ):
    chosenCutoff D k entry exitDelay bound hk S0 j=
      S0.start+(∑i∈Finset.range j,k i*plateauLength D k entry exitDelay bound hk S0 i)+
        k j*cutoffWithin D k entry exitDelay bound hk S0 j:=by
  rw [exact_cutoff_within,matched_depth]

theorem completed_ratio (L:ℝ) (j:ℕ):
    L^(∑i∈Finset.range j,k i*plateauLength D k entry exitDelay bound hk S0 i)=
      ∏i∈Finset.range j,(L^(k i))^(plateauLength D k entry exitDelay bound hk S0 i):=by
  induction j with
  | zero=>simp
  | succ j ih=>
    rw [Finset.sum_range_succ,Finset.prod_range_succ,pow_add,ih,pow_mul]

/-- Multiplying the literal new plateau ratios L₁^(k_i) gives
the old lattice spacing ratio at precisely the matched cutoff. -/
theorem cutoff_ratio (L:ℝ) (j:ℕ):
    L^(chosenCutoff D k entry exitDelay bound hk S0 j)=
      L^S0.start*(∏i∈Finset.range j,(L^(k i))^(plateauLength D k entry exitDelay bound hk S0 i))*
        (L^(k j))^(cutoffWithin D k entry exitDelay bound hk S0 j):=by
  rw [cutoff_depth,pow_add,pow_add,completed_ratio,pow_mul]

end
end XuGap.NativeCommonResidue947
#print axioms XuGap.NativeCommonResidue947.exact_plateau_length
#print axioms XuGap.NativeCommonResidue947.exact_cutoff_within
#print axioms XuGap.NativeCommonResidue947.matched_depth
#print axioms XuGap.NativeCommonResidue947.cutoff_depth
#print axioms XuGap.NativeCommonResidue947.cutoff_ratio

#print axioms XuGap.NativeCommonResidue947.completed_ratio

#print axioms XuGap.NativeCommonResidue947.cutoff_interior

#print axioms XuGap.NativeCommonResidue947.newDepth_strict

