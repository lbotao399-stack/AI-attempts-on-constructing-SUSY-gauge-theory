import ChargedWave.SumBlock
import ChargedWave.Trajectory

/-! An estimate before selection on one transported sum. The coefficients can be measured directly on the original cutoff and period. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

variable {tr : Trajectory} {R : Renormalization tr} {n : Names}
  {f g : Test} {h a A b B : ℝ}

def SumRow (R : Renormalization tr) (n : Names) (f g : Test) (h : ℝ)
    (a A b B : ℝ) (m i N : ℕ) : Prop :=
  ∃ u : ℝ, a * ((m:ℝ)+1) ≤ u ∧ u ≤ A * ((m:ℝ)+1) ∧
    b ≤ ‖scalar R n f g h m i N u‖ ∧ ‖scalar R n f g h m i N u‖ ≤ B

theorem sum_rows (s : Selection R) (d : ℕ) (hd : d ≤ 21) (pa : 0 < a) (pb : 0 < b)
    (v : Along (SumRow R n f g h a A b B)) : Single R n f g h s.p s.c d := by
  refine ⟨b,B,A,pb,1,fun D _ M => ?_⟩
  obtain ⟨m₀,p⟩ := exists_nat_gt (D / a)
  obtain ⟨m,t,u⟩ := simultaneous v (max m₀ M)
  refine ⟨m,le_of_max_le_right t,(pass_down s u).mono fun _ x => x.mono fun _ y j z => ?_⟩
  have j' : j < 21 := z.elim (fun e => by rw [e]; decide) (fun r => r.trans_le hd)
  obtain ⟨w,l,k,r,q⟩ := y ⟨j,j'⟩
  refine ⟨w,le_trans ?_ l,q,fun e => ⟨?_,r⟩⟩
  · rw [mul_comm, ← div_le_iff₀ pa]
    apply p.le.trans
    exact (Nat.cast_le.mpr ((le_of_max_le_left t).trans
      (Nat.le_add_right m j))).trans (le_add_of_nonneg_right zero_le_one)
  · change w ≤ A * (↑(m+j)+1) at k
    simpa only [e, Nat.add_zero, pow_one] using k

def SumSource (R : Renormalization tr) (n : Names) : Prop :=
  ∃ f g : Test, TimeOrdered ![f,g] ∧ ∃ h : ℝ, 0 < h ∧ ∃ a A b B : ℝ, 0 < a ∧ 0 < b ∧
    Along (SumRow R n f g h a A b B)

theorem single_of_sum {P : Programme} (z : SumSource P.R n) : SingleTest P n := by
  obtain ⟨f',g',o,h',p,a',A',b',B',pa,pb,v⟩ := z
  exact fun s _ => ⟨f',g',o,h',p,sum_rows s _ (min_le_right _ _) pa pb v⟩

theorem pair_of_sum {P : Programme} (z : SumSource P.R n) : Pair P n :=
  pair_of_single (single_of_sum z)

end ChargedWave

#print axioms ChargedWave.sum_rows
#print axioms ChargedWave.single_of_sum
#print axioms ChargedWave.pair_of_sum
