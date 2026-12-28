import XuGap.SpinOnBand
import XuGap.EnergyTower
import XuGap.OddBand

/-!
# Spatial anticommutation for the smoothed measurements, Xu D.2

Before restricting on the left, take inner products of the two
columns. The intermediate vectors run over the entire smooth domain.
-/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Real
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {D : Submodule ℂ H} {P : ℝ → H →L[ℂ] H} {E K r : ℝ}

structure LocalReading (S : Superalgebra D) (g : Grading D) (r K : ℝ) where
  op : H →L[ℂ] H
  act : Module.End ℂ D
  agrees : ∀ x : D, op x = act x
  symmetric : act.IsSymmetric
  even : Commute act g.core
  contract : ∀ x, ‖act x‖ ≤ ‖x‖
  derivative : ∀ x, r * ‖oddDiff (S.P 0) act x‖ ≤ K * ‖x‖
  smooth : BoundedTime S.shiftEnergy act

variable {S : Superalgebra D} {g : Grading D}
  (p : EnergyCut (S.P 0) P) (he : 0 < E) (hr : 0 < r) (hk : 0 ≤ K)
  (hu : r*E ≤ 1) (z : ℂ)

def LocalReading.scaled (A : LocalReading S g r K) : H →ₗ[ℂ] H :=
  (↑(√r) : ℂ) • (D.subtype.comp ((oddDiff (S.spin z) A.act).comp (p.core he.le)))

include hr hk hu in
theorem LocalReading.column_cost (A : LocalReading S g r K) (v : H) :
    ‖A.scaled p he z v‖ ≤ variationCost z K * ‖v‖ := by
  let x := p.core he.le v
  have hx : r * ‖S.P 0 x‖ ≤ ‖x‖ := by
    refine (mul_le_mul_of_nonneg_left (p.low E he.le x (p.core_fixed he.le v)) hr.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) hu
  change ‖(↑(√r) : ℂ) • (oddDiff (S.spin z) A.act x : H)‖ ≤ _
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg r),Submodule.norm_coe]
  exact (S.smooth_cost z hr hk A.contract A.derivative x hx).trans
    (mul_le_mul_of_nonneg_left (p.core_contract he.le v) (variationCost_nonneg _ _))

def LocalReading.column (A : LocalReading S g r K) : H →L[ℂ] H :=
  (A.scaled p he z).mkContinuous (variationCost z K) (A.column_cost p he hr hk hu z)

theorem LocalReading.bound (A : LocalReading S g r K) :
    ‖A.column p he hr hk hu z‖ ≤ variationCost z K :=
  (A.column p he hr hk hu z).opNorm_le_bound (variationCost_nonneg _ _)
    (A.column_cost p he hr hk hu z)

theorem LocalReading.project (A : LocalReading S g r K) :
    P E * A.column p he hr hk hu z =
    S.scaledRealCut z p he hr * compressed (P E) A.op - compressed (P E) A.op * S.scaledRealCut z p he hr :=
  ContinuousLinearMap.ext fun x => (S.realCut_diff z p he hr A.op A.act A.agrees x).symm

structure WardCore (S : Superalgebra D) (g : Grading D) : Prop where
  domain : TowerDomain S.shiftEnergy
  grade : Commute S.shiftEnergy g.core
  odd : ∀ i, S.Q i * g.core = -(g.core * S.Q i)
  bar : ∀ i, S.bar i * g.core = -(g.core * S.bar i)

/-- The local input on a pair consists of membership, the undifferentiated
even measurements' commutation with generators and their Ward partners, and
locality of an ordinary translation derivative. -/
def WardPair (A B : LocalReading S g r K) (z : ℂ) : Prop :=
  (∃ M, Observed S.dense M B.op ∧ CommutesWithWard g M (S.spin z) A.act) ∧
  Commute (oddDiff (S.spinP z) A.act) B.act

variable {A B : LocalReading S g r K}

include p in
theorem WardCore.anticommutes (w : WardCore S g) (h : WardPair A B z) :
    oddDiff (S.spin z) A.act * oddDiff (S.spin z) B.act +
    oddDiff (S.spin z) B.act * oddDiff (S.spin z) A.act = 0 := by
  obtain ⟨⟨M,hm,hv⟩,ht⟩ := h
  have h₁ := first_variation_local (S.cuts p) S.dense g w.grade (S.spin_hermitian z)
    (S.spin_odd z w.odd w.bar) (S.spin_shift z) (S.spin_order z)
    A.even A.symmetric A.smooth hv (fun F _ => w.domain.polynomial S.up F)
    hm B.agrees B.even
  refine locality_jacobi h₁ ?_
  rw [S.spin_square]
  change oddDiff _ _ * _ = _ * oddDiff _ _
  rw [two_smul ℂ]
  unfold oddDiff at *
  rw [add_mul,mul_add,add_sub_add_comm,add_mul,mul_add,ht.eq]

theorem WardCore.inner_sum (w : WardCore S g) (h : WardPair A B z) (v : H) :
    ⟪A.column p he hr hk hu z v,B.column p he hr hk hu z v⟫_ℂ +
    ⟪B.column p he hr hk hu z v,A.column p he hr hk hu z v⟫_ℂ = 0 := by
  let x := p.core he.le v
  let c := (↑(√r) : ℂ)
  have hp := LinearMap.congr_fun (w.anticommutes p z h) x
  rw [LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,
    LinearMap.zero_apply] at hp
  change ⟪c • oddDiff (S.spin z) A.act x,c • oddDiff (S.spin z) B.act x⟫_ℂ +
    ⟪c • oddDiff (S.spin z) B.act x,c • oddDiff (S.spin z) A.act x⟫_ℂ = 0
  rw [inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right,
    oddDiff_skew (S.spin_hermitian z) A.symmetric,oddDiff_skew (S.spin_hermitian z) B.symmetric,
    ← mul_add,← mul_add,← inner_add_right,← neg_add,hp,neg_zero,inner_zero_right,mul_zero,mul_zero]

#print axioms XuGap.LocalReading.column_cost
#print axioms XuGap.LocalReading.bound
#print axioms XuGap.LocalReading.project
#print axioms XuGap.WardCore.anticommutes
#print axioms XuGap.WardCore.inner_sum

end XuGap
