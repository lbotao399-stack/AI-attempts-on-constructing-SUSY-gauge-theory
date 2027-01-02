import HeightBalance.Limit

/-! Split the exact Gram product into its zero modes and its remaining factors. Read its first nonzero coefficient without taking inverses. -/
namespace XuGap.KernelOrder
noncomputable section
open scoped BigOperators

section
open Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
local notation "S" => Finset.univ.filter (fun i => d i = 0)
local notation "B" => fun i => C (d i) + C (1-d i)*X^2
local notation "T" => ∏ i, B i
local notation "Q" => ∏ i ∈ (S)ᶜ, B i

theorem split : T = X^(2*(S).card) * Q := by
  rw [← Finset.prod_mul_prod_compl S,pow_mul,← Finset.prod_const]
  exact congrArg (fun p => p * Q) (Finset.prod_congr rfl fun i h => by
    simp [(Finset.mem_filter.mp h).2])

theorem constant : (Q).coeff 0 = ∏ i ∈ (S)ᶜ, d i := by
  rw [coeff_zero_eq_eval_zero]
  change evalRingHom (0:ℝ) _ = _
  rw [map_prod]
  simp

theorem nonzero : (Q).coeff 0 ≠ 0 := by
  rw [constant]
  exact Finset.prod_ne_zero_iff.mpr fun i h y =>
    Finset.mem_compl.mp h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y⟩)

theorem order : (T).natTrailingDegree = 2*(S).card := by
  have a := nonzero d
  have y : Q ≠ 0 := by intro e; apply a; rw [e,coeff_zero]
  rw [split,natTrailingDegree_mul (pow_ne_zero _ X_ne_zero) y,
    natTrailingDegree_X_pow,natTrailingDegree_eq_zero.mpr (Or.inr a),add_zero]

theorem coefficient : (T).trailingCoeff = ∏ i ∈ (S)ᶜ, d i := by
  rw [split,trailingCoeff_mul]
  unfold trailingCoeff
  rw [natTrailingDegree_X_pow,natTrailingDegree_eq_zero.mpr (Or.inr (nonzero d)),
    constant,coeff_X_pow_self,one_mul]

theorem order_power (p : ℝ[X]) (h : p ≠ 0) (k : ℕ) :
    (p^k).natTrailingDegree = k*p.natTrailingDegree := by
  induction k with
  | zero => rw [pow_zero,Nat.zero_mul,natTrailingDegree_eq_zero]; right; simp
  | succ k ih =>
    rw [pow_succ,natTrailingDegree_mul (pow_ne_zero _ h) h,ih,Nat.succ_mul]

theorem coefficient_power (p : ℝ[X]) (k : ℕ) :
    (p^k).trailingCoeff = p.trailingCoeff^k := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero,trailingCoeff,
      (natTrailingDegree_eq_zero (p:=(1:ℝ[X]))).mpr (Or.inr (by simp))]
    simp
  | succ k ih => rw [pow_succ,trailingCoeff_mul,ih,pow_succ]

end

/-! The nullity of the actual Gram operator equals twice the order of its oriented Pfaffian in the mass. The first coefficient is the product of exactly the surviving fourth roots. -/
section
open Polynomial ActualFiniteSU2OverlapU01
open MassPolynomial (pf)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n)
local notation "D" => overlap U
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "p" => pf U
local notation "S" => Finset.univ.filter (fun i => d i = 0)

def nullity := (S).card

def orderAtZero := (p).natTrailingDegree

theorem cut :
    ModeProduct.leading D (nullity U) = ∏ i ∈ (S)ᶜ, ModeProduct.weight (d i) := by
  exact ModeProduct.exact_product D S 0 le_rfl
    (fun i h => ((ModeProduct.weight_zero D i).mpr (Finset.mem_filter.mp h).2).le)
    (fun _ _ => Real.sqrt_nonneg _)

theorem earlier (j : ℕ) (e : j < orderAtZero U) : (p).coeff j = 0 :=
  coeff_eq_zero_of_lt_natTrailingDegree e

include g lo even

theorem twice : nullity U = 2 * orderAtZero U := by
  have b := MassPolynomial.at_one β U g lo even
  have a : p ≠ 0 := by intro e; rw [e,eval_zero] at b; exact zero_ne_one b
  have y := order d
  rw [← MassPolynomial.fourth β U g even,order_power _ a] at y
  unfold nullity orderAtZero
  omega

theorem first : (p).coeff (orderAtZero U) = ModeProduct.leading D (nullity U) := by
  apply (pow_left_inj₀ (MassPolynomial.positive β U g lo even _)
    (ModeProduct.leading_nonneg _ _) (by decide : 4 ≠ 0)).mp
  change (p).trailingCoeff^4 = _
  rw [← coefficient_power,MassPolynomial.fourth β U g even,coefficient,cut,
    ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => (ModeProduct.root (ModeProduct.nonnegative D i)).symm

theorem positive : 0 < (p).coeff (orderAtZero U) := by
  rw [first β U g lo even]
  exact (ModeProduct.positive_iff D _ (Finset.card_le_univ _)).mpr (le_refl _)

end

end
end XuGap.KernelOrder
#print axioms XuGap.KernelOrder.split
#print axioms XuGap.KernelOrder.constant
#print axioms XuGap.KernelOrder.nonzero
#print axioms XuGap.KernelOrder.order
#print axioms XuGap.KernelOrder.coefficient
#print axioms XuGap.KernelOrder.order_power
#print axioms XuGap.KernelOrder.coefficient_power
#print axioms XuGap.KernelOrder.nullity
#print axioms XuGap.KernelOrder.orderAtZero
#print axioms XuGap.KernelOrder.cut
#print axioms XuGap.KernelOrder.earlier
#print axioms XuGap.KernelOrder.twice
#print axioms XuGap.KernelOrder.first
#print axioms XuGap.KernelOrder.positive
