import ChargedWave.Trajectory

/-! Elementary charged estimates supplying a window. The inverse coupling here is the running value at the tier of the profile. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

structure Input (l : Chart) (a A C : ℝ) (m i N : ℕ) : Prop where
  lo : a * ((m:ℝ)+1) ≤ l.ratio m i N
  hi : l.ratio m i N ≤ A * ((m:ℝ)+1)
  cap : ∀ j < l.tier m,
    |(l.step i N j).diag - 1| ≤ 1/4 ∧ |(l.step i N j).mix| ≤ 1/4
  price : |cost (l.step i N) (l.tier m) Step.even - Real.log (l.ratio m i N)| ≤ C
  charge : 4 * ∑ j ∈ Finset.range (l.tier m), |(l.step i N j).mix| ≤ C

variable {l : Chart} {a A C : ℝ}

theorem reach (l : Chart) : Along fun m _ N => l.tier m ≤ N :=
  Eventually.of_forall fun _ => Eventually.of_forall fun _ => eventually_ge_atTop _

theorem price_windows (pa : 0 < a) (t : Along (Input l a A C)) : Along (Window l a A C) := by
  apply (t.and (reach l)).mono
  rintro m i N ⟨x,r⟩
  have p : 0 < l.ratio m i N := lt_of_lt_of_le (by positivity) x.lo
  exact ⟨r,drift_of_cap p x.cap x.price x.charge,x.lo,x.hi⟩

theorem charge_budget {s : ℕ → Step} {q : ℕ} {b : ℕ → ℝ} (h : Summable b)
    (p : ∀ j, 0 ≤ b j) (u : ∀ j < q, |(s j).mix| ≤ b j) :
    4 * ∑ j ∈ Finset.range q, |(s j).mix| ≤ 4 * ∑' j, b j := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (Finset.sum_le_sum (fun j t => u j (Finset.mem_range.mp t))).trans
    (h.sum_le_tsum _ (fun j _ => p j))

end ChargedWave

#print axioms ChargedWave.reach
#print axioms ChargedWave.price_windows
#print axioms ChargedWave.charge_budget
