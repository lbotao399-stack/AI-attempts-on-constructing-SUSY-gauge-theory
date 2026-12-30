import Mathlib.Tactic

/-! Original Orders (1),(2), three unit multiplicities with the actual
inner {divergence,W} block. Degree-one normal coefficient recovery;
tangential field derivative remains in degree zero. -/
namespace XuGap.ActualOriginalThreeCurrentNormal851
noncomputable section

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- A vector normal derivative representative with the W coordinate eliminated. -/
def dW (p0 p1 : ℝ) : ℝ := -p0-p1

theorem inner_normal01 (p0 p1 : ℝ) :
    p0 - (1/2 : ℝ)*(p0+dW p0 p1) = p0+p1/2 := by
  unfold dW
  ring

theorem inner_normal10 (p0 p1 : ℝ) :
    p1 - (1/2 : ℝ)*(p1+dW p0 p1) = p1+p0/2 := by
  unfold dW
  ring

/-- The degree-one part of the two genuine H terms: q0(B1), q1(B0),
D0(A1), D1(A0) are actual field-valued normal coefficients. -/
def hnormal (q0B1 q1B0 D0A1 D1A0 : F) (p0 p1 : ℝ) : F :=
  (p1 - (1/2 : ℝ)*(p1+dW p0 p1)) • q0B1
    + p0 • D0A1
    + (p0 - (1/2 : ℝ)*(p0+dW p0 p1)) • q1B0
    + p1 • D1A0

theorem exact_first_normal (q0B1 q1B0 D0A1 D1A0 : F) (p : ℝ) :
    hnormal q0B1 q1B0 D0A1 D1A0 0 p =
      p • (q0B1 + (1/2 : ℝ) • q1B0 + D1A0) := by
  unfold hnormal
  rw [inner_normal10, inner_normal01]
  simp only [zero_div,add_zero,zero_smul,add_zero,zero_add,smul_add,smul_smul]
  rw [show p/2 = p*(1/2 : ℝ) by ring]

/-- Actual Orders field-valued identity up to common degree-zero
tangential field terms. Compare zero and unit normal probes, not a
separated substitution for a field equation inside a contact. -/
theorem actual_recover_contact
    (C0 C1 tangL tangH q0B1 q1B0 D0A1 D1A0 : F)
    (hOrders : ∀ p0 p1 : ℝ,
      tangL + p0 • C1 + p1 • C0 =
        tangH + hnormal q0B1 q1B0 D0A1 D1A0 p0 p1) :
    C0 = q0B1 + (1/2 : ℝ) • q1B0 + D1A0 := by
  have h0 := hOrders 0 0
  rw [exact_first_normal] at h0
  simp only [zero_smul,add_zero] at h0
  have h1 := hOrders 0 1
  rw [exact_first_normal] at h1
  simp only [zero_smul,one_smul,add_zero] at h1
  rw [h0] at h1
  exact add_left_cancel h1

end
end XuGap.ActualOriginalThreeCurrentNormal851

#print axioms XuGap.ActualOriginalThreeCurrentNormal851.inner_normal01
#print axioms XuGap.ActualOriginalThreeCurrentNormal851.inner_normal10
#print axioms XuGap.ActualOriginalThreeCurrentNormal851.exact_first_normal
#print axioms XuGap.ActualOriginalThreeCurrentNormal851.actual_recover_contact
