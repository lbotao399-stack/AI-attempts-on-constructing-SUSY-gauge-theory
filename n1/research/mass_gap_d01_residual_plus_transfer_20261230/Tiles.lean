import LatticeDag.Shift

/-! An exact finite partition using the prescribed coarse grid. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}
open Real

def roof (x : ℝ) : ℂ := (smoothTransition (x+1) : ℂ) - smoothTransition x

theorem roof_line {M : ℕ} {y : ℝ} (h : |y| + 1 ≤ M) :
    ∑ n ∈ Finset.range (2*M), roof (y - ((n : ℝ) - M)) = 1 := by
  let g : ℕ → ℂ := fun n => (smoothTransition (y - ((n : ℝ) - M) + 1) : ℂ)
  have e (n : ℕ) : roof (y - ((n : ℝ) - M)) = g n - g (n+1) := by
    unfold roof g
    rw [show y - (((n+1 : ℕ) : ℝ) - M) + 1 = y - (n - M : ℝ) by push_cast; ring]
  simp_rw [e]
  rw [Finset.sum_range_sub']
  have h1 : 1 ≤ y - ((0 : ℕ) - (M : ℝ)) + 1 := by
    push_cast
    linarith [neg_le_abs y]
  have h0 : y - (((2*M : ℕ) : ℝ) - M) + 1 ≤ 0 := by
    push_cast
    linarith [le_abs_self y]
  unfold g
  rw [smoothTransition.one_of_one_le h1,smoothTransition.zero_of_nonpos h0]
  simp

def tiles (M : ℕ) : Finset (Fin 4 → ℕ) :=
  Fintype.piFinset fun _ => Finset.range (2*M)

def offset (M : ℕ) (n : Fin 4 → ℕ) : Fin 4 → ℤ := fun j => n j - (M : ℤ)

def latticeSize (a d : ℝ) : ℕ := ⌈d/a⌉₊ + 1

theorem tiles_card {a d : ℝ} (ha : 0 < a) (hd : a ≤ d) :
    ((tiles (latticeSize a d)).card : ℝ) ≤ (6/a)^4 * d^4 := by
  have e (M : ℕ) : (tiles M).card = (2*M)^4 := by
    simp [tiles,Fintype.card_piFinset]
  have h : 1 ≤ d / a := (one_le_div ha).2 hd
  rw [e,← mul_pow]
  push_cast
  refine pow_le_pow_left₀ (by positivity) ?_ 4
  have b := Nat.ceil_lt_add_one (show 0 ≤ d / a from zero_le_one.trans h)
  unfold latticeSize
  push_cast
  rw [show 6 / a * d = 6 * (d / a) by ring]
  linarith

def boxMask (a : ℝ) (x : E4) : ℂ := ∏ j, roof (x j / a)

theorem window_total (D : Notes tr) (ha : 0 < D.a₀)
    {d : ℝ} {x : E4} (hx : ∀ j, |x j| ≤ d) :
    let M := latticeSize D.a₀ d
    ∑ n ∈ tiles M, boxMask D.a₀ (x - gridVec D (offset M n)) = 1 := by
  intro M
  let u := fun (j : Fin 4) (n : ℕ) => roof (x j / D.a₀ - ((n : ℝ) - M))
  have h (j : Fin 4) : ∑ n ∈ Finset.range (2*M), u j n = 1 := by
    apply roof_line
    rw [abs_div,abs_of_pos ha]
    have := (div_le_div_of_nonneg_right (hx j) ha.le).trans (Nat.le_ceil _)
    simp only [M,latticeSize,Nat.cast_add,Nat.cast_one]
    exact add_le_add this le_rfl
  have hh (n : Fin 4 → ℕ) :
      boxMask D.a₀ (x - gridVec D (offset M n)) = ∏ j, u j (n j) := by
    apply Finset.prod_congr rfl
    intro j _
    apply congrArg roof
    change (x j - D.a₀ * (((n j : ℤ) - M : ℤ) : ℝ)) / D.a₀ = _
    push_cast
    field_simp
  simp_rw [hh]
  unfold tiles
  rw [← Finset.prod_univ_sum _ u]
  simp [h]

#print axioms MassLift.roof
#print axioms MassLift.roof_line
#print axioms MassLift.tiles
#print axioms MassLift.offset
#print axioms MassLift.latticeSize
#print axioms MassLift.tiles_card
#print axioms MassLift.boxMask
#print axioms MassLift.window_total

end MassLift
end
