import ChargeLimit.ModeRadius

/-! The square of the Hermitian Wilson operator on each flat hopping mode. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Dispersion

variable {N : ℕ+} {cut : Lattice N} {z : Phase} {u : Component N → ℂ} {i : Fin 4}

def Joint (cut : Lattice N) (z : Phase) (u : Component N → ℂ) :=
  ∀ i, hopping cut (trivialField N) i *ᵥ u = z i • u

def block (z : Phase) : Spin := mass z • 1 + slash (sine z)

lemma Joint.unitary (h : Joint cut z u) (hu : u ≠ 0) : Unitary z :=
  phase_unit cut u z h hu

lemma spin_scale (r : ℝ) (A : Spin) :
    onSpin (N:=N) (r • A) = r • onSpin A := by
  ext p q
  simp only [onSpin,Matrix.of_apply,Matrix.smul_apply]
  split_ifs <;> simp [mul_assoc]

lemma spin_add (A B : Spin) :
    onSpin (N:=N) (A+B) = onSpin A + onSpin B := by
  ext p q
  simp only [onSpin,Matrix.of_apply,Matrix.add_apply]
  split_ifs <;> simp [add_mul]

lemma twisted (z : Phase) :
    gammaFive * (block z * (gammaFive * block z)) = energy z • (1 : Spin) := by
  have he : gammaFive * block z * gammaFive = mass z • 1 - slash (sine z) := by
    rw [block,mul_add,slash_five,add_mul,mul_smul_comm,mul_one,
      smul_mul_assoc,five_sq,neg_mul,mul_assoc,five_sq,mul_one]
    rfl
  rw [← mul_assoc,← mul_assoc,he,sub_mul,block,mul_add,mul_add,slash_sq,
    smul_mul_assoc,smul_mul_assoc,one_mul,one_mul,mul_smul_comm,mul_one,energy]
  module

lemma Joint.hermitian (h : Joint cut z u) (hu : u ≠ 0) :
    hermitianWilson cut (trivialField N) *ᵥ u =
      onSpin (gammaFive * block z) *ᵥ u := by
  have hw : wilson cut (trivialField N) *ᵥ u = onSpin (block z) *ᵥ u := by
    have he := wilson_eigen cut u z h hu 1
    rw [spin_one,Matrix.one_mulVec,mul_one] at he
    exact he
  rw [hermitianWilson,← Matrix.mulVec_mulVec,hw,Matrix.mulVec_mulVec,spin_mul]

theorem Joint.square (h : Joint cut z u) (hu : u ≠ 0) :
    hermitianWilson cut (trivialField N) *ᵥ (hermitianWilson cut (trivialField N) *ᵥ u) =
      energy z • u := by
  have hw : ∀ A : Spin, wilson cut (trivialField N) *ᵥ (onSpin A *ᵥ u) =
      onSpin (block z * A) *ᵥ u := wilson_eigen cut u z h hu
  rw [h.hermitian hu,hermitianWilson,← Matrix.mulVec_mulVec,hw,Matrix.mulVec_mulVec,
    spin_mul,twisted,spin_scale,spin_one,Matrix.smul_mulVec,Matrix.one_mulVec]

end ChargeLimit.Dispersion
