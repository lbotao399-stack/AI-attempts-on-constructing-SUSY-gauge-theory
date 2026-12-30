import OrderedMass.Telescoping

/-! Replace the provisional scalar by any other scalar in the actual undivided fields. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N : ℕ}
variable {z y : ℕ → ℕ → Label → Test → ℂ} {w : Word} {d K : ℝ}

abbrev Subtraction := ℕ → ℕ → Label → Test → ℂ

def plainFactor (R : Renormalization tr) (z : Subtraction) (i N : ℕ) (p : Mark) :
    Config (tr.size i N) → Obs (tr.size i N) :=
  R.smear i N p.1 p.2 - z i N p.1 p.2 • 1

def delta (y z : Subtraction) (i N : ℕ) (p : Mark) : ℂ :=
  y i N p.1 p.2 - z i N p.1 p.2

theorem plain_good (R : Renormalization tr) (z : Subtraction) (i N : ℕ) (p : Mark) :
    plainFactor R z i N p ∈ Compact.Good (tr.size i N) :=
  (Compact.Good _).sub_mem (good_smear R i N _ _) ((Compact.Good _).smul_mem _ (good_const 1))

theorem plain_value (R : Renormalization tr) (z : Subtraction) (i N : ℕ) (w : Word) :
    wordVal R z i N w = baseWord (tr.β i N) (tr.m i N) (plainFactor R z i N) w := by
  unfold wordVal baseWord
  congr 1
  funext U
  rw [list_eval]
  simp only [wordObs, plainFactor, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
    Algebra.algebraMap_eq_smul_one]

theorem plain_change (R : Renormalization tr) (y z : Subtraction) (i N : ℕ) :
    displaced (plainFactor R z i N) (delta y z i N) = plainFactor R y i N := by
  funext p
  simp only [displaced, plainFactor, delta, sub_smul]
  abel

theorem scalar_change (hd : 0 ≤ d) (he : ∀ p ∈ w, ‖delta y z i N p‖ ≤ d)
    (hs : ∀ t : Word, t.Sublist w → t.length < w.length → ‖wordVal R z i N t‖ ≤ K) :
    ‖wordVal R y i N w - wordVal R z i N w‖ ≤ price w.length K d := by
  have h := perturb (tr.β i N) (tr.m i N) (plain_good R z i N) (K := K) hd
    (delta y z i N) w [] (by
      intro t ht hl
      rw [List.nil_append, ← plain_value]
      exact hs t ht hl) he
  rw [plain_value, plain_value]
  simpa only [hybrid, List.map_nil, List.prod_nil, one_mul, plain_change,
    List.nil_append, baseWord] using h

#print axioms OrderedMass.Subtraction
#print axioms OrderedMass.plainFactor
#print axioms OrderedMass.delta
#print axioms OrderedMass.plain_good
#print axioms OrderedMass.plain_value
#print axioms OrderedMass.plain_change
#print axioms OrderedMass.scalar_change

end OrderedMass
end
