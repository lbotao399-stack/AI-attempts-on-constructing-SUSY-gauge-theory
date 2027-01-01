import ChargedWave.Size

/-! Sharp endpoints for the two scalar estimates, including a calibration with identically vanishing ordered observation. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

def worst (b c : ℝ) : Readings := ⟨b,b,(-2*(b-c) : ℝ)⟩

theorem achieve_floor {b c : ℝ} (p : 0 < c) (q : c ≤ b) :
    Bounds (worst b c) b c (2*b) ∧ 4 * ‖evaluate (worst b c) 1 1‖ = c * (1^2 + 1^2) := by
  have bp := p.trans_le q
  have t : evaluate (worst b c) 1 1 = (c:ℂ) / 2 := by
    simp only [evaluate, worst, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat,
      Complex.ofReal_neg]
    ring
  constructor
  · refine ⟨bp,p,q,by linarith,le_rfl,le_rfl,le_rfl,?_,?_,?_⟩
    all_goals simp only [worst, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg bp.le,
      abs_of_nonpos (show -2*(b-c) ≤ 0 by linarith)]
    all_goals linarith
  rw [t, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p]
  ring

theorem no_margin : (worst 1 0).plus.re = 1 ∧ (worst 1 0).minus.re = 1 ∧
    (worst 1 0).skew.re = -2 ∧ evaluate (worst 1 0) 1 1 = 0 := by
  norm_num [worst, evaluate]

theorem achieve_size :
    let a : Readings := ⟨1,1,1⟩
    Bounds a 1 1 1 ∧ 8 * ‖evaluate a 1 1‖ = 3 * 1 * (1^2 + 1^2) := by
  dsimp
  constructor
  · constructor <;> norm_num
  norm_num [evaluate, norm_div]

end ChargedWave

#print axioms ChargedWave.achieve_floor
#print axioms ChargedWave.no_margin
#print axioms ChargedWave.achieve_size
