import ChargeLimit.FreeGramOrder
import ChargeLimit.FreeGramPositive
import ChargeLimit.MassGram

/-! The row of γ(F)λ includes both orientations. Its squared Euclidean length is exactly 24 times the squared spin length. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

abbrev Spin := Fin 4 → ℂ

def blade (d : Cube.Pair) : Mat := gamma d.val.1 * gamma d.val.2

def word (v : Spin) (a : Cube.Input) : ℂ :=
  2 * (v ᵥ* blade a.1) a.2

def vector (v : Spin) (a : Cube.Input) : ℂ := clock a.1 * word v a

lemma blade_unit (d : Cube.Pair) : blade d * (blade d)ᴴ = 1 := by
  rw [blade,Matrix.conjTranspose_mul,adjoint_gamma,adjoint_gamma,← Matrix.mul_assoc,
    Matrix.mul_assoc (gamma _),square,Matrix.mul_one,square]

lemma blade_energy (d : Cube.Pair) (v : Spin) : Minor.energy (v ᵥ* blade d) = Minor.energy v := by
  apply Complex.ofReal_injective
  rw [← MassBound.squared,← MassBound.squared,star_vecMul,dotProduct_comm,
    ← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,blade_unit,Matrix.one_mulVec,
    dotProduct_comm]

lemma clock_norm (d : Cube.Pair) : ‖clock d‖ = 1 := by
  have h := congrArg norm (clock_one d)
  rw [norm_mul,norm_star,norm_one] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [sq,h,one_pow])

theorem vector_energy (v : Spin) : Minor.energy (vector v) = 24 * Minor.energy v := by
  rw [Minor.energy,Fintype.sum_prod_type]
  have h (d : Cube.Pair) :
      (∑ j, ‖vector v (d,j)‖^2) = 4 * Minor.energy v := by
    rw [← blade_energy d v]
    simp only [vector,word,norm_mul,clock_norm,one_mul,mul_pow,← Finset.mul_sum]
    norm_num [Minor.energy]
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_univ,size_pairs,nsmul_eq_mul]
  ring

def unitSpin (α : Fin 4) : Spin := Pi.single α 1

lemma unit_energy (α : Fin 4) : Minor.energy (unitSpin α) = 1 := by
  simp [unitSpin,Minor.energy,Pi.single_apply,apply_ite norm,ite_pow]

lemma word_unit (α : Fin 4) (a : Cube.Input) :
    word (unitSpin α) a = 2 * blade a.1 α a.2 := by
  simp [word,unitSpin]

end ChargeLimit.FreeGram
