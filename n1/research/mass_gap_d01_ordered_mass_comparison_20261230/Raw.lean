import OrderedMass.Denominator

/-! Uniform massive contact through finite Taylor tests, before dividing by the vacuum. -/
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
open LatticeDag.Ordered
variable {R' : Renormalization tr} {z' : Subtraction} {𝓥 : Finset Label}
variable {k r r' : ℕ} {δ M η : ℝ}
variable {φ : ℂ → ℂ} {a b : ℝ} {S : Word → Prop}

def rawTest (R : Renormalization tr) (z : Subtraction) (R' : Renormalization tr)
    (z' : Subtraction) (i N : ℕ) (φ : ℂ → ℂ) (a : ℝ) (w : Word) : Prop :=
  ∃ A ∈ mix (tr.size i N) 2, A 1 = wordObs R z i N w - product R' z' i N w ∧
    TaylorBudget a (weighted (multiplier tr i N φ) (amplitude (tr.β i N) (tr.m i N) A))

theorem plain_obs (R : Renormalization tr) (z : Subtraction) (i N : ℕ) (w : Word) :
    wordObs R z i N w = (w.map (plainFactor R z i N)).prod := by
  funext U
  rw [list_eval]
  simp only [wordObs, plainFactor, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
    Algebra.algebraMap_eq_smul_one]

theorem raw_good (R : Renormalization tr) (z : Subtraction) (i N : ℕ) (w : Word) :
    wordObs R z i N w ∈ Compact.Good (tr.size i N) :=
  (plain_obs R z i N w).symm ▸ product_good (plain_good R z i N) w

theorem raw_comparison (h : vacuumInput tr i N φ b) (hb : b ≤ 1/2)
    (hw : rawTest R z R' z' i N φ a w) :
    ‖wordVal R z i N w - wordO R' z' i N w‖ ≤ 2*a := by
  obtain ⟨A,hA,he,ht⟩ := hw
  have hdiff := difference_ratio h hb hA ht
  rw [he] at hdiff
  have heq := expect_sub (tr.β i N) (tr.m i N) (raw_good R z i N w) (ordered_good R' z' i N w) 1
  rw [one_smul, one_mul] at heq
  rw [product_expect, wordVal, ← heq]
  exact hdiff

#print axioms OrderedMass.rawTest
#print axioms OrderedMass.plain_obs
#print axioms OrderedMass.raw_good
#print axioms OrderedMass.raw_comparison

end OrderedMass
end
