import FirstPeriod.First

/-! A one-step three-lines argument moves an outer witness into the common shift interval. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy
open SlopeSelection Recon Recon.OnePt

namespace FirstPeriod

variable {fam : CouplingFamily} {S : Disk fam} {j l K : ℕ} {C₁ : ℝ}

/-- The interval loses at most a factor of two in radius. -/
theorem move_in {A M W : ℝ} (w : 0 < W) (m0 : 0 ≤ M)
    (h0 : 0 < C₁) (hI : fam.lo + 4*C₁ ≤ fam.hi)
    {D : ℂ → ℂ} (hd : DifferentiableOn ℂ D (Metric.ball 0 S.R))
    (bd : ∀ z ∈ Metric.ball (0 : ℂ) S.R, ‖D z‖ ≤ Real.exp (M*W))
    (price : 0 ≤ A)
    {x : ℝ} (hx : x ∈ fam.I) (lo : Real.exp (-((A-M-1)/2*W)) ≤ ‖D x‖) :
    ∃ y ∈ Icc (fam.lo+C₁) (fam.hi-C₁), Real.exp (-(A*W)) ≤ ‖D y‖ := by
  obtain ⟨m,hm⟩ : ∃ m, m = (fam.lo+fam.hi)/2 := ⟨_, rfl⟩
  obtain ⟨r,hr⟩ : ∃ r, r = (fam.hi-fam.lo)/2-C₁ := ⟨_,rfl⟩
  have lo0 := S.lo
  have hiR := S.hi
  by_contra miss
  have small (y : ℝ) (hy : |y-m| ≤ r) : ‖D y‖ ≤ Real.exp (-(A*W)) := by
    obtain ⟨a,b⟩ := abs_le.mp hy
    exact (not_le.mp fun h => miss ⟨y, ⟨by linarith, by linarith⟩, h⟩).le
  have up := three_lines (D := D) (R := S.R) (m := m) (r := r)
    (b := Real.exp (-(A*W))) (B := Real.exp (M*W)) hd
    (by linarith) (by linarith) (by linarith) (by linarith) (Real.exp_pos _).le
    (Real.exp_le_exp.2 (by nlinarith)) bd small (x := x)
    (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at up
  have := Real.exp_le_exp.1 (lo.trans up)
  linarith

end FirstPeriod

#print axioms FirstPeriod.move_in
