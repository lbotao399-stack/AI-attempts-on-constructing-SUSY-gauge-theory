import MassPolynomial.PartialSum

/-! Split the determinant polynomial by any chosen set of modes. Each block has nonnegative coefficients and value one at mass one. -/
namespace XuGap.MassPolynomial
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 ActualU2ChargeOrientation ActualU2VacuumSign
open Polynomial
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n)
local notation "D" => overlap U
local notation "d" => ModeProduct.spectrum D

def block (s : Finset (Slot n)) := ∏ i ∈ s, (C (d i) + C (1-d i)*X^2)
variable (s : Finset (Slot n))
local notation "P" => block U s

theorem normalized : eval 1 P = 1 := by
  change evalRingHom (1:ℝ) _ = _
  rw [block,map_prod]
  simp

theorem constant_term : eval 0 P = ∏ i ∈ s, d i := by
  change evalRingHom (0:ℝ) _ = _
  rw [block,map_prod]
  simp

theorem block_positive (j : ℕ) : 0 ≤ (P).coeff j := by
  have h := stable_prod s (fun i => C (d i) + C (1-d i)*X^2)
    (fun i => factor _ (ModeProduct.nonnegative D i)
      (ModeProduct.interval D (ModeProduct.dirac U) i))
  have e : Aligned P := h _ (dvd_refl _)
  have v := e j
  rwa [normalized,one_mul] at v

theorem block_degree : (P).natDegree ≤ 2*s.card := by
  rw [block,mul_comm]
  refine (natDegree_prod_le _ _).trans ?_
  rw [← smul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum (fun i _ => (natDegree_add_le _ _).trans (max_le ?_ ?_))
  · simp
  · refine (natDegree_mul_le).trans ?_
    simp

include g even in
theorem split : P * block U sᶜ = (pf U)^4 := by
  rw [block,block,Finset.prod_mul_prod_compl,fourth β U g even]

end

/-! A k-slot massless word needs only Pfaffian coefficients through order twice k. The positive mass tests those coefficients and does not replace the law. -/
section
open ActualFiniteSU2OverlapU01 ActualU2ChargeOrientation ActualU2VacuumSign
open Polynomial
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n)
local notation "D" => overlap U
local notation "d" => ModeProduct.spectrum D
variable (m : ℝ) (hm : 0 < m) (u : m ≤ 1) (k : ℕ)

include g lo even hm u in
theorem truncated :
    ModeProduct.leading D k * (Real.sqrt m)^k ≤ eval m (truncate (2*k) (pf U)) := by
  by_cases z : k ≤ Fintype.card (Slot n)
  · obtain ⟨s,a,_,e⟩ := ModeProduct.largest D k z
    have t := partial_lower (block_positive U s) (block_positive U sᶜ)
      (2*k) m hm.le u (by rw [← a]; exact block_degree U s) (normalized U s)
    rw [split β U g even,constant_term] at t
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0)
      (truncate_nonneg (positive β U g lo even) _ _ hm.le)
    refine le_trans (le_of_eq ?_) (t.trans (truncate_power (positive β U g lo even) _ _ hm.le 4))
    rw [e,mul_pow,← Finset.prod_pow,← pow_mul,mul_comm k 4,pow_mul,
      show (Real.sqrt m)^4 = m^2 by
        rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt hm.le],
      ← pow_mul,mul_comm]
    congr 1
    exact Finset.prod_congr rfl (fun i _ => ModeProduct.root (ModeProduct.nonnegative D i))
  · rw [ModeProduct.overfull D k (Nat.lt_of_not_ge z)
      (fun i => ModeProduct.unit (ModeProduct.interval D (ModeProduct.dirac U) i)),zero_mul]
    exact truncate_nonneg (positive β U g lo even) _ _ hm.le

include g lo even hm u in
theorem finite_bound :
    ModeProduct.leading D k ≤
      (∑ l ∈ Finset.range (2*k+1), (pf U).coeff l * m^l) / (Real.sqrt m)^k := by
  rw [le_div_iff₀ (by positivity),← evaluate]
  exact truncated β U g lo even m hm u k

end

end
end XuGap.MassPolynomial
#print axioms XuGap.MassPolynomial.block
#print axioms XuGap.MassPolynomial.normalized
#print axioms XuGap.MassPolynomial.constant_term
#print axioms XuGap.MassPolynomial.block_positive
#print axioms XuGap.MassPolynomial.block_degree
#print axioms XuGap.MassPolynomial.split
#print axioms XuGap.MassPolynomial.truncated
#print axioms XuGap.MassPolynomial.finite_bound
