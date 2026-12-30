import SectorRunning.Boundary

/-! The two normalized positive weights enclose the point kernel on a full interval. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
open Complex
variable {r : ℝ}

def heat (t : ℝ) (x : Plane) : ℝ := Real.exp (-t * x.1)

def gap (r t : ℝ) (upper : Bool) : ℝ := if upper then t - 4*r else t + 4*r

def Disk.weight (b : Disk r) (t : ℝ) (upper : Bool) (x : Plane) : ℝ :=
  heat (gap r t upper) x * ‖transform b.μ x.1 (x.2 * I)‖^2

theorem Disk.point_bounds (b : Disk r) {t u : ℝ} (hd : |u - t| ≤ r) {x : Plane}
    (hx : 0 ≤ x.2 ∧ x.2 ≤ x.1) :
    b.weight t false x ≤ heat u x ∧ heat u x ≤ b.weight t true x := by
  have hr := (abs_nonneg _).trans hd
  have he : 0 ≤ x.1 := hx.1.trans hx.2
  obtain ⟨hm,hM⟩ := b.cone hr hx.1 hx.2
  have ht := abs_le.mp hd
  simp only [Disk.weight,gap,heat, ↓reduceIte,Bool.false_eq_true]
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hM 2) (Real.exp_pos _).le)
    rw [pow_two,← Real.exp_add,← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_nonneg hr he, mul_le_mul_of_nonneg_right ht.2 he]
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ zero_le_one hm 2) (Real.exp_pos _).le)
    rw [one_pow,mul_one, Real.exp_le_exp]
    nlinarith [mul_nonneg hr he, mul_le_mul_of_nonneg_right ht.1 he]

#print axioms SectorRunning.heat
#print axioms SectorRunning.gap
#print axioms SectorRunning.Disk.weight
#print axioms SectorRunning.Disk.point_bounds

end SectorRunning
end
