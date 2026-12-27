import XuGap.BallCharge

/-!
# The four spin directions and their exact translation squares
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D} {Γ Q A B : Module.End ℂ D} {G : Superalgebra D}
    {P : ℝ → H →L[ℂ] H} {e : ℝ} {z : ℂ}

theorem square_polar {O : Type*} [Ring O] [Algebra ℂ O] (f : Fin 2 → O)
    (h : ∀ i j, f i * f j + f j * f i = 0) (z : ℂ) :
    (f 0 + z • f 1) * (f 0 + z • f 1) = 0 := by
  have d (i) : f i * f i = 0 :=
    (smul_eq_zero.mp ((two_smul ℂ _).trans (h i i))).resolve_left two_ne_zero
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,d,smul_zero,zero_add,add_zero,
    ← smul_add,h]

theorem mixed_polar {O : Type*} [Ring O] [Algebra ℂ O] (f g : Fin 2 → O) (z w : ℂ) :
    (f 0 + z • f 1) * (g 0 + w • g 1) + (g 0 + w • g 1) * (f 0 + z • f 1) =
      (f 0 * g 0 + g 0 * f 0) + w • (f 0 * g 1 + g 1 * f 0) +
      z • (f 1 * g 0 + g 0 * f 1) + (z*w) • (f 1 * g 1 + g 1 * f 1) := by
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add,smul_smul,mul_comm w z]
  abel

def Superalgebra.nullP (G : Superalgebra D) (z : ℂ) :=
  ((1+Complex.normSq z : ℝ) : ℂ) • G.P 0 + ((2*z.re : ℝ) : ℂ) • G.P 1 +
  ((-2*z.im : ℝ) : ℂ) • G.P 2 + ((1-Complex.normSq z : ℝ) : ℂ) • G.P 3

theorem Superalgebra.real_square (G : Superalgebra D) (z : ℂ) :
    G.realQ z * G.realQ z = (2:ℂ) • G.nullP z := by
  have c : z + conj z = ((2*z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
    ring
  have d : z*Complex.I - conj z*Complex.I = ((-2*z.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    ring
  rw [realQ,realCharge,add_mul,mul_add,square_polar _ G.qq,
    zero_add,mul_add (G.bar 0 + conj z • G.bar 1) (G.Q 0 + z • G.Q 1),
    square_polar _ G.bb,add_zero,mixed_polar G.Q G.bar z (conj z)]
  simp only [G.mixed,bispinor,if_true,show (1:Fin 2) ≠ 0 by decide,
    show (0:Fin 2) ≠ 1 by decide,if_false,nullP,← c,← d,Complex.mul_conj,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one]
  module

structure ChargeParity (G : Superalgebra D) (Γ : Module.End ℂ D) : Prop where
  power : PowerCore (1+G.P 0)
  invol : Γ * Γ = 1
  herm : HermitianCore Γ
  even : Commute (1+G.P 0) Γ
  left : ∀ i, Γ * G.Q i = -(G.Q i * Γ)
  right : ∀ i, Γ * G.bar i = -(G.bar i * Γ)

theorem ChargeParity.core (p : ChargeParity G Γ) (hz : ‖z‖ ≤ 1) :
    OddChargeCore (1+G.P 0) Γ (G.realQ z) := by
  refine ⟨p.power,p.invol,p.herm,G.real_hermitian z,?_,p.even,?_,
    8,by norm_num,G.real_control p.power hz⟩
  · simp only [Superalgebra.realQ,realCharge,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
      p.left,p.right,smul_neg,neg_add]
  unfold Superalgebra.realQ realCharge
  refine (Commute.one_left _).add_left ?_
  exact ((G.commQ 0 0).add_right ((G.commQ 0 1).smul_right z)).add_right
    ((G.commBar 0 0).add_right ((G.commBar 0 1).smul_right (conj z)))

#print axioms XuGap.square_polar
#print axioms XuGap.mixed_polar
#print axioms XuGap.Superalgebra.real_square
#print axioms XuGap.ChargeParity.core

end XuGap
