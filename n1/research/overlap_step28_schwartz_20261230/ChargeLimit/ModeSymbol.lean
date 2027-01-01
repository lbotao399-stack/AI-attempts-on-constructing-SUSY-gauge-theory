import ChargeLimit.ModeSquare

/-! The exact free symbol of twice the paper overlap, with the same cut and normalization. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Dispersion

variable {N : ℕ+} {cut : Lattice N} {z : Phase} {u : Component N → ℂ} {i : Fin 4}

def symbol (z : Phase) : Spin := 1 + (radius z)⁻¹ • block z
def scalar (z : Phase) : ℝ := 1 + mass z / radius z
def vector (z : Phase) : Momentum := fun i => sine z i / radius z

lemma slash_scale (a : ℝ) (p : Momentum) :
    slash (a • p) = a • slash p := by
  simp only [slash,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext b c
  simp [Complex.real_smul]
  ring

theorem split (z : Phase) : symbol z = scalar z • 1 + slash (vector z) := by
  have he : vector z = (radius z)⁻¹ • sine z := by
    ext i
    simp [vector,div_eq_mul_inv,mul_comm]
  rw [symbol,block,smul_add,he,slash_scale,scalar,add_smul,one_smul,smul_smul,
    div_eq_inv_mul,add_assoc]

theorem Joint.action (h : Joint cut z u) :
    (2:ℝ) • (overlap cut (trivialField N) *ᵥ u) = onSpin (symbol z) *ᵥ u := by
  by_cases hu : u = 0
  · simp [hu]
  have hz := h.unitary hu
  have ha := Matrix.isHermitian_iff_isSelfAdjoint.mp (step02 cut _ trivial_regular).1
  have hs := sign_mulVec (hermitianWilson cut (trivialField N)) ha (radius z)
    hz.pos u (by rw [h.square hu,hz.radius_sq])
  rw [overlap,Matrix.smul_mulVec,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul,
    Matrix.add_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,hs,h.hermitian hu,
    Matrix.mulVec_smul,Matrix.mulVec_mulVec,spin_mul,← mul_assoc,five_sq,one_mul,
    symbol,spin_add,spin_one,spin_scale,Matrix.add_mulVec,Matrix.one_mulVec,
    Matrix.smul_mulVec]

end ChargeLimit.Dispersion
