import PairedWords.SpinStep

/-! A spin derivative of order d uses only slots and internal links from the d-step box. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 145000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {S T : Set (Site n)}
open LatticeMove XuGap.ActualMicroscopicRowsU01
variable {D r : ℕ} {x y z : Site n} {U V : Config n}

theorem spin_near (U : Config n) (ds : List (Fin 4)) {i j : Slot n}
    (h : spinDiffs U ds i j ≠ 0) : j.1 ∈ patch i.1 ds.length := by
  induction ds generalizing i with
  | nil =>
    by_cases e : i = j
    · subst i; exact patch_self _ _
    · simp [spinDiffs,Matrix.one_apply,e] at h
  | cons μ ds ih =>
    rw [show spinDiffs U (μ::ds) = wilsonDiff U μ * spinDiffs U ds from rfl,Matrix.mul_apply] at h
    obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hk
    rw [List.length_cons,Nat.add_comm]
    exact patch_add (near_hop (i := i) (j := k) U μ h1) (ih h2)

theorem spin_step_sum (U : Config n) (i j : Slot n) (μ : Fin 4) (ds : List (Fin 4)) :
    spinDiffs U (μ::ds) i j = ∑ k, wilsonDiff U μ i k * spinDiffs U ds k j := by
  rw [show spinDiffs U (μ::ds) = wilsonDiff U μ * spinDiffs U ds from rfl,Matrix.mul_apply]

theorem spin_local (ds : List (Fin 4)) (i j : Slot n) (h : OnLinks (patch i.1 D) U V)
    (hd : ds.length ≤ D) : spinDiffs U ds i j = spinDiffs V ds i j := by
  induction ds generalizing D i with
  | nil => simp only [spinDiffs,List.foldr]
  | cons μ ds ih =>
    change ds.length + 1 ≤ D at hd
    refine (spin_step_sum U i j μ ds).trans (Eq.trans ?_ (spin_step_sum V i j μ ds).symm)
    refine Finset.sum_congr rfl fun k _ => ?_
    have sw : wilsonDiff U μ i k = wilsonDiff V μ i k :=
      step_local (i := i) (j := k) h (le_trans (Nat.succ_le_succ (Nat.zero_le _)) hd) μ
    refine (congrArg (· * spinDiffs U ds k j) sw).trans ?_
    by_cases hz : wilsonDiff V μ i k = 0
    · simp only [hz,zero_mul]
    have hy : k.1 ∈ patch i.1 1 := near_hop (i := i) (j := k) V μ hz
    have hh : OnLinks (patch k.1 ds.length) U V := h.smaller hy ((Nat.add_comm 1 ds.length).le.trans hd)
    exact congrArg (wilsonDiff V μ i k * ·) (ih (D := ds.length) k hh le_rfl)

theorem local_spin_row (U : Config n) (ds : List (Fin 4)) (i : Slot n) (hd : ds.length ≤ D) :
    row (spinDiffs U ds i) ∈ localized (patch i.1 D) := by
  rw [row]
  apply Submodule.sum_mem
  intro j _
  by_cases e : spinDiffs U ds i j = 0
  · simp [e]
  exact Submodule.smul_mem _ _ (local_slot (patch_raise hd (spin_near U ds e)))

#print axioms PairedWords.spin_near
#print axioms PairedWords.spin_step_sum
#print axioms PairedWords.spin_local
#print axioms PairedWords.local_spin_row

end PairedWords
end
