import SeaRows.Columns
import SeaRows.Charge

/-! Two ordered microscopic rows. The right column uses the full charge inverse. The second Weyl row has spin partner sign fixed by the original matrix J. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

open ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew

abbrev Row (n : ℕ) := Slot n → ℂ

def col (f : Row n) : Vec n := (WithLp.equiv 2 (Slot n → ℂ)).symm f
def dual (f : Row n) : Vec n := col (star f)
def mate (g : Row n) : Vec n := act (-charge) (col g)
def spinRow (f : Row n) : Row n := Jᵀ *ᵥ star f

def line (A : Op n) (f g : Row n) : ℂ :=
  f ⬝ᵥ ((A * -charge) *ᵥ g)

def piece (U : Config n) (A : Op n) (f g : Row n) (c : ℝ) : ℂ :=
  line (heightProjection U c * A) f g

omit [NeZero n] in
theorem dual_norm (f : Row n) : ‖dual f‖ = ‖col f‖ := by
  have t : ‖dual f‖ ^ 2 = ‖col f‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i _
    change ‖star (f i)‖ ^ 2 = ‖f i‖ ^ 2
    simp
  nlinarith [norm_nonneg (col f),norm_nonneg (dual f)]

theorem mate_norm (g : Row n) : ‖mate g‖ = ‖col g‖ :=
  unit_length _ charge_inverse _

theorem right_spin (f : Row n) : mate (spinRow f) = act chir (dual f) := by
  have t : col (spinRow f) = act Jᵀ (dual f) := rfl
  rw [mate,t,← apply_mul,partner]

omit [NeZero n] in
theorem line_inner (A : Op n) (f g : Row n) :
    line A f g = ⟪dual f,act A (mate g)⟫_ℂ := by
  rw [mate,← apply_mul,EuclideanSpace.inner_eq_star_dotProduct]
  change f ⬝ᵥ ((A * -charge) *ᵥ g) = ((A * -charge) *ᵥ g) ⬝ᵥ star (star f)
  rw [star_star,dotProduct_comm]

theorem flip_row {A : Op n} (hC : Aᵀ * charge = charge * A) (f g : Row n) :
    line A f g = -line A g f := by
  rw [line,line,← Matrix.vecMul_transpose,skew_matrix hC,Matrix.vecMul_neg,
    dotProduct_neg,Matrix.dotProduct_mulVec,dotProduct_comm]

theorem uncut (U : Config n) (A : Op n) (f g : Row n) :
    ∑ c ∈ spectrumRows U, piece U A f g c = line A f g := by
  simp only [piece,line_inner,apply_mul,← inner_sum,resolution]

include h in
theorem flip_piece {A : Op n} (ha : Commute (inverseEnergy U) A)
    (hC : Aᵀ * charge = charge * A) (f g : Row n) (c : ℝ) :
    piece U A f g c = -piece U A g f c :=
  flip_row (height_charge h c ha hC) f g

theorem block_line {A : Op n} (ha : Commute (inverseEnergy U) A)
    (f g : Row n) (c : ℝ) :
    piece U A f g c = ⟪act (star A) (act (heightProjection U c) (dual f)),
      act (heightProjection U c) (mate g)⟫_ℂ := by
  rw [piece,line_inner,apply_mul,adj_left,← apply_mul A,← (height_commutes ha c).eq,
    apply_mul (heightProjection U c) A,project_inner]

theorem block_pull {A : Op n} (ha : Commute (inverseEnergy U) A)
    (f g : Row n) (c : ℝ) :
    piece U A f g c = ⟪act (heightProjection U c) (act (star A) (dual f)),
      act (heightProjection U c) (mate g)⟫_ℂ := by
  rw [block_line ha,← apply_mul (star A),← (height_commutes (energy_adj ha) c).eq,apply_mul]

#print axioms XuGap.SeaRows.Row
#print axioms XuGap.SeaRows.col
#print axioms XuGap.SeaRows.dual
#print axioms XuGap.SeaRows.mate
#print axioms XuGap.SeaRows.spinRow
#print axioms XuGap.SeaRows.line
#print axioms XuGap.SeaRows.piece
#print axioms XuGap.SeaRows.dual_norm
#print axioms XuGap.SeaRows.mate_norm
#print axioms XuGap.SeaRows.right_spin
#print axioms XuGap.SeaRows.line_inner
#print axioms XuGap.SeaRows.flip_row
#print axioms XuGap.SeaRows.uncut
#print axioms XuGap.SeaRows.flip_piece
#print axioms XuGap.SeaRows.block_line
#print axioms XuGap.SeaRows.block_pull

end XuGap.SeaRows
