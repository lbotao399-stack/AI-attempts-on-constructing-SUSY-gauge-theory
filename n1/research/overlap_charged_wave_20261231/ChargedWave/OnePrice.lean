import ChargedWave.Even
import ChargedWave.Profiles

/-! In the sum direction the mixing estimate drops out, even when an odd factor vanishes. The measured datum is a single ordered entry. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

structure Price (l : Chart) (a A C : ℝ) (m i N : ℕ) : Prop where
  lo : a * ((m:ℝ)+1) ≤ l.ratio m i N
  hi : l.ratio m i N ≤ A * ((m:ℝ)+1)
  pos : ∀ j < l.tier m, 0 < (l.step i N j).even
  even : |cost (l.step i N) (l.tier m) Step.even - Real.log (l.ratio m i N)| ≤ C

theorem priced_even {l : Chart} {a A C : ℝ} {m i N : ℕ} (r : 0 < a)
    (p : Price l a A C m i N) :
    Real.exp (-C) * a * ((m:ℝ)+1) ≤ weight (l.step i N) (l.tier m) Step.even ∧
    weight (l.step i N) (l.tier m) Step.even ≤ Real.exp C * A * ((m:ℝ)+1) := by
  have pos : 0 < l.ratio m i N := lt_of_lt_of_le (by positivity) p.lo
  obtain ⟨q,t⟩ := abs_le.mp p.even
  rw [← exp_cost p.pos, mul_assoc, mul_assoc (Real.exp C)]
  constructor
  · apply (mul_le_mul_of_nonneg_left p.lo (Real.exp_pos (-C)).le).trans
    rw [← Real.exp_log pos, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · apply le_trans _ (mul_le_mul_of_nonneg_left p.hi (Real.exp_pos C).le)
    rw [← Real.exp_log pos, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

variable {tr : Trajectory} {R : Renormalization tr} {n : Names} {f g : Test}
  {h a A C b B : ℝ} {l : Chart}

theorem sum_of_price (o : TimeOrdered ![f,g]) (hp : 0 < h) (pa : 0 < a) (pb : 0 < b)
    (v : Along (Price l a A C))
    (u : Along fun m i N => b ≤ ‖(finite R n f g h l m i N).plus‖ ∧
      ‖(finite R n f g h l m i N).plus‖ ≤ B) : SumSource R n := by
  refine ⟨f,g,o,h,hp,Real.exp (-C)*a,Real.exp C*A,b,B,by positivity,pb,?_⟩
  apply (v.and u).mono
  rintro m i N ⟨x,y⟩
  rw [sum_forward] at y
  have bounds := priced_even pa x
  exact ⟨_,bounds.1,bounds.2,y⟩

end ChargedWave

#print axioms ChargedWave.priced_even
#print axioms ChargedWave.sum_of_price
