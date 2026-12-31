import RealSlopes.Convex
import RealSlopes.Bare

/-! Independence for the same family, both normalized partition functions and every real reading. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {fam : CouplingFamily} {S : Disk fam}

theorem fixed_value (size : PartitionSize S) {t : ℝ}
    {W : ℕ → ℕ → ℂ → ℂ} (f : Formulas (outside S t) W) :
    Magnetic.vacuum ((fam.tr fam.lo).size 0 0) t 0 =
      Magnetic.vacuum ((fam.tr fam.lo).size 0 0) ((fam.tr fam.lo).β 0 0) 0 := by
  let n := (fam.tr fam.lo).size 0 0
  let p := (outside S t).FP 0 0
  let b := (outside S t).b 0 0
  let u (z : ℂ) := p z * Complex.exp (W 0 0 z)
  have point (z : ℂ) : u z = zP n (b z) := by
    change (outside S t).FP 0 0 z * Complex.exp (W 0 0 z) = _
    rw [f.FP_def, mul_comm _ (zP _ _), mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, mul_one]
  obtain ⟨_,h⟩ := size
  have hp : ContinuousAt p (fam.lo : ℂ) :=
    ((h 0 0).2.1.differentiableAt (Metric.isOpen_ball.mem_nhds (left_ball S))).continuousAt
  have hw : ContinuousAt (W 0 0) (fam.lo : ℂ) :=
    ((f.W_hol 0 0).differentiableAt (Metric.isOpen_ball.mem_nhds (left_ball S))).continuousAt
  have val := vertical fam.lo (f := u) (zP n t) (hp.mul hw.cexp) fun z hz => by
    rw [point]
    simp only [b, outside, hz, ↓reduceIte]
  rw [point, show b fam.lo = ((fam.tr fam.lo).β 0 0 : ℂ) from
      (outside S t).b_eq 0 0 fam.lo ⟨le_rfl, fam.lt.le⟩, zP_real, zP_real] at val
  exact val.symm

theorem separation {l K : ℕ} {C₁ : ℝ} (e : Five S l K C₁) :
    ∃ T : Disk fam, T.F = S.F ∧ T.FP = S.FP ∧ T.w = S.w ∧ T.R = S.R ∧
      (∀ i N (x : ℝ), T.b i N x = S.b i N x) ∧ Five T l K C₁ ∧
      ¬CouplingRate T ∧ ∀ W, ¬Formulas T W := by
  obtain ⟨t,ht,h⟩ := different ((fam.tr fam.lo).lattice 0 0) ((fam.tr fam.lo).β 0 0)
  exact ⟨outside S t, rfl, rfl, rfl, rfl, fun i N x => by simp [outside],
    outside_five e t, fails_coupling S ht, fun _ f => h (fixed_value e.size f)⟩

end RealSlopes

#print axioms RealSlopes.fixed_value
#print axioms RealSlopes.separation
