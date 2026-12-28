import XuGap.ChargeEnergy
import XuGap.SmoothTwist

/-!
# Hermitian charges for the null chart, Xu D.2

Use the spinor (1,z) without normalizing it. The direction thus carries
the factor two from the mixed anticommutator of the two Weyl charges.
-/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} (S : Superalgebra D) (z : ℂ)

def Superalgebra.spinQ : Module.End ℂ D := S.Q 0 + z • S.Q 1

def Superalgebra.spinBar : Module.End ℂ D := S.bar 0 + conj z • S.bar 1

def Superalgebra.spin : Module.End ℂ D := S.spinQ z + S.spinBar z

def Superalgebra.spinP : Module.End ℂ D :=
  bispinor S.P 0 0 + conj z • bispinor S.P 0 1 +
  z • bispinor S.P 1 0 + (z * conj z) • bispinor S.P 1 1

theorem Superalgebra.spin_hermitian : (S.spin z).IsSymmetric := by
  intro x y
  simp only [Superalgebra.spin,Superalgebra.spinQ,Superalgebra.spinBar,LinearMap.add_apply,
    LinearMap.smul_apply,inner_add_left,inner_smul_left,S.adj,S.adj_bar,inner_add_right,
    inner_smul_right,starRingEnd_apply,star_star]
  abel

theorem Superalgebra.spin_comm (j : Fin 4) : Commute (S.P j) (S.spin z) := by
  unfold Superalgebra.spin Superalgebra.spinQ Superalgebra.spinBar
  change S.P j * _ = _ * S.P j
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,(S.commQ j 0).eq,
    (S.commQ j 1).eq,(S.commBar j 0).eq,(S.commBar j 1).eq]

theorem Superalgebra.spin_shift : Commute S.shiftEnergy (S.spin z) :=
  (Commute.one_left _).add_left (S.spin_comm z 0)

theorem Superalgebra.spin_odd {G : Module.End ℂ D}
    (h : ∀ i, S.Q i * G = -(G * S.Q i)) (k : ∀ i, S.bar i * G = -(G * S.bar i)) :
    S.spin z * G = -(G * S.spin z) := by
  unfold Superalgebra.spin Superalgebra.spinQ Superalgebra.spinBar
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,h,k,smul_neg,neg_add]

theorem weyl_zero (A : Fin 2 → Module.End ℂ D)
    (h : ∀ i j, A i * A j + A j * A i = 0) (b : ℂ) :
    (A 0 + b • A 1) * (A 0 + b • A 1) = 0 := by
  have hd (i) : A i * A i = 0 := by
    have e := h i i
    rw [← two_smul ℂ,smul_eq_zero] at e
    exact e.resolve_left (by norm_num)
  simp only [add_mul,mul_add,mul_smul_comm,smul_mul_assoc,hd,
    smul_zero,zero_add,add_zero,← smul_add,h]

theorem Superalgebra.spin_mixed :
    S.spinQ z * S.spinBar z + S.spinBar z * S.spinQ z = (2:ℂ) • S.spinP z := by
  let a := S.Q
  let b := S.bar
  have e : S.spinQ z * S.spinBar z + S.spinBar z * S.spinQ z =
      (a 0 * b 0 + b 0 * a 0) +
      conj z • (a 0 * b 1 + b 1 * a 0) +
      z • (a 1 * b 0 + b 0 * a 1) +
      (z * conj z) • (a 1 * b 1 + b 1 * a 1) := by
    simp only [a,b,Superalgebra.spinQ,Superalgebra.spinBar,mul_add,add_mul,mul_smul_comm,
      smul_mul_assoc,smul_add,smul_smul,mul_comm (conj z) z]
    abel
  unfold a b at e
  rw [e,S.mixed,S.mixed,S.mixed,S.mixed]
  simp only [Superalgebra.spinP,smul_add,smul_comm (2:ℂ)]

theorem Superalgebra.spin_square : S.spin z * S.spin z = (2:ℂ) • S.spinP z := by
  have hq : S.spinQ z * S.spinQ z = 0 := weyl_zero S.Q S.qq z
  have hb : S.spinBar z * S.spinBar z = 0 := weyl_zero S.bar S.bb (conj z)
  rw [Superalgebra.spin,add_mul,mul_add,mul_add,hq,hb,zero_add,add_zero,S.spin_mixed]

#print axioms XuGap.Superalgebra.spin_hermitian
#print axioms XuGap.Superalgebra.spin_comm
#print axioms XuGap.Superalgebra.spin_shift
#print axioms XuGap.Superalgebra.spin_odd
#print axioms XuGap.weyl_zero
#print axioms XuGap.Superalgebra.spin_mixed
#print axioms XuGap.Superalgebra.spin_square

end XuGap
