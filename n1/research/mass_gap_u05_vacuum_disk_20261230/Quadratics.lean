import SeaDisk.FactorLine

/-! All zeros of every active physical mass factor lie on the imaginary axis, including zero modes. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory Polynomial
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords BoundaryWords
open XuGap.ActualU2GaugeMass XuGap.ActualU1SignScalarU01
open LatticeGap hiding Good
open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {z : ℂ} {k d : ℕ} {A B : Op n}
open scoped ComplexOrder
variable {x : ℝ}

theorem quad_axis (h : x ∈ Set.Icc (0:ℝ) 1) : Axial (massQuad x) := by
  intro w t
  simp only [massQuad,eval_add,eval_C,eval_mul,eval_pow,eval_X] at t
  rcases h.2.eq_or_lt with rfl|e
  · norm_num at t
  have b : 0 < 1-x := sub_pos.mpr e
  have p : ((1-x:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr b.ne'
  have v : -(w^2) = ((x/(1-x):ℝ):ℂ) := by
    rw [Complex.ofReal_div,eq_div_iff p]
    linear_combination -t
  rw [v]
  exact pos_real (div_nonneg h.1 b.le)

theorem density_axis (he : Even n) (h : gaugeDensity β U ≠ 0) : Axial (density β U) := by
  intro w e
  have g : ((gaugeDensity β U):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  have t := congrArg (Polynomial.eval w) (density_fourth he h).symm
  rw [fourthLine,eval_mul,eval_pow,eval_C,eval_prod,eval_pow,e,zero_pow (by decide)] at t
  obtain ⟨i,_,v⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp t).resolve_left (pow_ne_zero 4 g))
  exact quad_axis (eigen_window h i) w v

theorem density_mirror (he : Even n) (h : gaugeDensity β U ≠ 0) :
    Mirrored (density β U) := by
  rw [Mirrored,← pow_comp,density_fourth he h]
  apply Polynomial.funext
  intro w
  simp only [eval_comp,eval_neg,eval_X,fourthLine,eval_mul,eval_pow,eval_C,eval_prod,
    massQuad,eval_add,neg_sq]

#print axioms SeaDisk.quad_axis
#print axioms SeaDisk.density_axis
#print axioms SeaDisk.density_mirror

end SeaDisk
end
