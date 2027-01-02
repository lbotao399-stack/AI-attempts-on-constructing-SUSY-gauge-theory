import Paper.Index
import YM.CF.Lattice.Reference

/-!
# One-particle change from Pauli colour to the symmetric square

The imaginary scalar cancels the negative sign of the invariant symmetric
form in the Pauli basis. The projector transport here uses identical cuts.
-/

set_option autoImplicit false
noncomputable section
namespace Paper.Occupied
open Matrix YM.CF YM.CF.Lat YM.CF.SU YM.CF.Index.Section
open YM.CF.Fock (cutM)
open scoped Matrix.Norms.L2Operator Kronecker

variable {N : ℕ+}

def colourBasis : Matrix Slot (Fin 3) ℂ := Complex.I • basis'

theorem colourBasis_turn (g : E) :
    (matter g).val * colourBasis = colourBasis * (adE g).val := by
  rw [colourBasis,Matrix.mul_smul,Matrix.smul_mul,basis_turn]

theorem colourBasis_iso : colourBasisᴴ * colourBasis = 1 := by
  rw [colourBasis,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    basis_iso,smul_smul,Complex.star_def,Complex.conj_I,neg_mul,Complex.I_mul_I,
    neg_neg,one_smul]

theorem colourBasis_co : colourBasis * colourBasisᴴ = 1 := by
  rw [colourBasis,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    basis_co,smul_smul,Complex.star_def,Complex.conj_I,mul_neg,Complex.I_mul_I,
    neg_neg,one_smul]

theorem colourBasis_pair (u : Lat.Vect) : colourBasis * colourBasisᵀ = Pair.fullM u := by
  have hb : basis' * basis'ᵀ = -Pair.fullM u := by
    have hr : rt ^ 2 = 2 := by rw [sq,rt_sq]
    ext ⟨a,i⟩ ⟨b,j⟩
    fin_cases a
    fin_cases b
    fin_cases i <;> fin_cases j <;>
      simp [basis',basis,Pair.fullM,Pair.pairM,Pair.pairing,Matrix.mul_apply,
        Fin.sum_univ_three] <;>
      ring_nf <;> simp [Complex.I_sq,hr] <;> norm_num
  rw [colourBasis,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Complex.I_mul_I,neg_one_smul,hb,neg_neg]

/-- The same colour change at every site and spin. -/
def colour (N : ℕ+) : Matrix (Model N) (Component N) ℂ := spread N colourBasis

theorem colour_iso (N : ℕ+) : (colour N)ᴴ * colour N = 1 := by
  rw [colour,spread_star,spread_mul,colourBasis_iso,spread_one]

theorem colour_co (N : ℕ+) : colour N * (colour N)ᴴ = 1 := by
  rw [colour,spread_star,spread_mul,colourBasis_co,spread_one]

theorem colour_transpose (N : ℕ+) : (colour N)ᵀ = spread N colourBasisᵀ := by
  ext ⟨x,i,p⟩ ⟨y,j,q⟩
  by_cases e : x = y
  · subst y
    by_cases h : i = j
    · subst j
      simp [colour,spread]
    simp [colour,spread,h,Ne.symm h]
  simp [colour,spread,e,Ne.symm e]

theorem colour_spin (A : Op SpinIdx) :
    colour N * onSpin A = spin N Slot A * colour N := by
  rw [← spin_is]
  exact (carry_spin colourBasis A).symm

theorem colour_pair (N : ℕ+) :
    colour N * onSpin realForm * (colour N)ᵀ = Cfield (uniqueR N) := by
  rw [colour_spin,Matrix.mul_assoc,colour_transpose,colour,spread_mul,
    colourBasis_pair (basisKet 0),spin,jump_spread]
  simp only [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rfl

private theorem upper_eq (N : ℕ+) :
    (1/2 : ℝ) • (1 + onSpin (N := N) gammaFive) = onSpin (cutM plusHalf) := by
  rw [raising,← Paper.spin_one]
  ext p q
  by_cases h : p.1 = q.1
  · simp only [onSpin,Matrix.of_apply,if_pos h,Matrix.smul_apply,Matrix.add_apply,
      Complex.real_smul,smul_eq_mul]
    change _ = (1 / 2 : ℂ) * (_ + gammaFive _ _) * _
    push_cast
    ring
  simp [onSpin,h]

theorem colour_reference (N : ℕ+) :
    colour N * ((1/2 : ℝ) • (1 + onSpin (N := N) gammaFive)) * (colour N)ᴴ =
      cutM (upperP N) := by
  rw [upper_eq,colour_spin,Matrix.mul_assoc,colour_co,Matrix.mul_one,plane_diag]

theorem colour_projector (cut : Lattice N) (W : Bkg N)
    (hm : PlaqBound matter W (1/60)) (ha : PlaqBound adE W (1/60)) :
    sea matter W cut * colour N = colour N * positivePart cut (fun e => ofE (W e)) := by
  exact (carry_frame matter adE colourBasis colourBasis_turn cut W).projector
    (band matter W cut hm) (band adE W cut ha)

/-- Literal two-hop links, at a common antiperiodic seam. -/
theorem colour_doubled (cut : Lattice N) (U : GaugeField (N*2))
    (hm : PlaqBound matter (Cube.links (fun e => toE (U e))) (1/60))
    (ha : PlaqBound adE (Cube.links (fun e => toE (U e))) (1/60)) :
    sea matter (Cube.links (fun e => toE (U e))) cut * colour N =
      colour N * positivePart cut (fermionLinks U) := by
  rw [colour_projector cut _ hm ha,links_is]

end Paper.Occupied
