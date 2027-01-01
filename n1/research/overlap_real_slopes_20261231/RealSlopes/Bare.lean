import RealSlopes.Five

/-! Preserve both entire data functions and all on-axis readings, changing only the extension of the bare coupling. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {fam : CouplingFamily} {S : Disk fam}

def outside (S : Disk fam) (t : ℝ) : Disk fam where
  R := S.R
  pos := S.pos
  lo := S.lo
  hi := S.hi
  w := S.w
  F := S.F
  FP := S.FP
  b i N z := if z.im = 0 then S.b i N z else t
  F_eq := S.F_eq
  FP_eq := S.FP_eq
  b_eq i N x hx := by simp [S.b_eq i N x hx]

theorem outside_five {l K : ℕ} {C₁ : ℝ} (e : Five S l K C₁) (t : ℝ) :
    Five (outside S t) l K C₁ :=
  by
    refine ⟨e.size, e.twist, e.point, e.shift, ?_⟩
    intro A ε hε
    filter_upwards [e.sign A ε hε] with i hi
    intro x hx c hc H r u a
    exact hi x hx c hc H r u ⟨a.pos, a.vacuum, a.ratio, a.energy⟩

theorem vertical (x : ℝ) {f : ℂ → ℂ} (a : ℂ) (hc : ContinuousAt f (x:ℂ))
    (he : ∀ z, z.im ≠ 0 → f z = a) : f x = a := by
  let v (r : ℝ) := (x:ℂ) + (r:ℂ) * Complex.I
  have h : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (x:ℂ)) := by
    have t : Continuous v := by unfold v; fun_prop
    simpa [v] using t.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  have t : Tendsto (f ∘ v) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (he _ (by simpa [v] using (show 0 < r from hr).ne')).symm
  exact tendsto_nhds_unique (hc.tendsto.comp h) t

theorem left_ball (S : Disk fam) : (fam.lo : ℂ) ∈ Metric.ball (0 : ℂ) S.R := by
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg S.lo]
  linarith [S.hi, fam.lt, S.pos]

theorem fails_coupling (S : Disk fam) {t : ℝ} (ht : t ≠ (fam.tr fam.lo).β 0 0) :
    ¬CouplingRate (outside S t) := by
  rintro ⟨_,h⟩
  have a := vertical fam.lo (f := (outside S t).b 0 0) t
    (((h 0 0).1.differentiableAt (Metric.isOpen_ball.mem_nhds (left_ball S))).continuousAt)
    (fun z hz => by simp [outside, hz])
  rw [(outside S t).b_eq 0 0 _ ⟨le_rfl,fam.lt.le⟩] at a
  exact ht (Complex.ofReal_injective a.symm)

end RealSlopes

#print axioms RealSlopes.outside_five
#print axioms RealSlopes.vertical
#print axioms RealSlopes.left_ball
#print axioms RealSlopes.fails_coupling
