import ChargedWave.Growth
import ChargedWave.Mixing
import ChargedWave.Observation

/-! A single finite lattice supplies the two fields, both products, the coupling list and the vacuum. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

structure Chart where
  tier : ℕ → ℕ
  step : ℕ → ℕ → ℕ → Step
  beta : ℕ → ℕ → ℕ → ℝ

def Chart.ratio (l : Chart) (m i N : ℕ) : ℝ := l.beta i N (l.tier m) / l.beta i N 0

variable {tr : Trajectory}

def finite (R : Renormalization tr) (n : Names) (f g : Test) (h : ℝ)
    (l : Chart) (m i N : ℕ) : Readings :=
  let z := carried (l.step i N) n.φ n.φb (l.tier m)
  channels (measured R f g h m i N) (z.1 + z.2) (z.1 - z.2)

theorem rewrite_finite (R : Renormalization tr) (n : Names) (f g : Test) (h : ℝ)
    (l : Chart) (m i N : ℕ) :
    finite R n f g h l m i N = observed R n f g h m i N
      (weight (l.step i N) (l.tier m) Step.even)
      (weight (l.step i N) (l.tier m) Step.odd) := by
  simp only [finite, observed, plus_prod, minus_prod]

structure Window (l : Chart) (a A C : ℝ) (m i N : ℕ) : Prop where
  reach : l.tier m ≤ N
  drift : Drift (l.step i N) (l.tier m) (l.ratio m i N) C
  lo : a * ((m:ℝ)+1) ≤ l.ratio m i N
  hi : l.ratio m i N ≤ A * ((m:ℝ)+1)

theorem finite_row {R : Renormalization tr} {n : Names} {f g : Test} {h a A C b c B : ℝ}
    {l : Chart} {m i N : ℕ} (w : Window l a A C m i N)
    (e : Bounds (finite R n f g h l m i N) b c B) (p : 0 < a) :
    ∃ u t : ℝ, Row R n f g h m i N u t b c B ∧
      floorRate a C * ((m:ℝ)+1) ≤ u ∧ floorRate a C * ((m:ℝ)+1) ≤ t ∧
      u ≤ Real.exp C * A * ((m:ℝ)+1) := by
  rw [rewrite_finite] at e
  have g' := prices w.drift w.lo w.hi
  have d := mul_pos (floor_pos p C) (show 0 < (m:ℝ)+1 by positivity)
  exact ⟨_,_,⟨d.trans_le g'.1, d.trans_le g'.2.1, e⟩,g'⟩

end ChargedWave

#print axioms ChargedWave.rewrite_finite
#print axioms ChargedWave.finite_row
