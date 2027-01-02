import FieldCost
import SignCriterion

/-! # Reflection bound for mixed products at the original Wilson weight -/
namespace Paper.Reflection
open Occupied
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} {ι : Type*} (Z : Matrix Field Field ℂ)
    (s : Finset ι) (l : ι → List (Lattice N × Field))
    (c : ι → C(GaugeField (N*2), ℂ)) (b : Bool)
    {k e a d : ℕ} {A R m : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R)
    (hk : ∀ i ∈ s, (l i).length ≤ k)
    (hc : ∀ U, ∑ i ∈ s, ‖c i U‖ ≤ A * (N.val:ℝ)^e)
    (hrow : ∀ z, ∑ i, ‖Z z i‖ ≤ R * (N.val:ℝ)^a)
    (hm : 0 < m) (hm1 : m ≤ 1) (hd : m⁻¹ ≤ (N.val:ℝ)^d)

include hR hk hc hm hd in
theorem fieldSum_cost (U : GaugeField (N*2)) :
    ∑ i ∈ s, ‖c i U‖ * (12 * (R * (N.val:ℝ)^a) * m⁻¹)^(l i).length ≤
      A * (12*R)^k * (N.val:ℝ)^(e+(a+d)*k) := by
  have hn : (1:ℝ) ≤ (N.val:ℝ) := by exact_mod_cast N.pos
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hv : 1 ≤ 12*R * (N.val:ℝ)^(a+d) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hn)
  have he : 12 * (R * (N.val:ℝ)^a) * m⁻¹ ≤ 12*R * (N.val:ℝ)^(a+d) := by
    rw [pow_add,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  calc
    _ ≤ (∑ i ∈ s, ‖c i U‖) * (12*R * (N.val:ℝ)^(a+d))^k := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (pow_le_pow_left₀ (by positivity) he _).trans (pow_le_pow_right₀ hv (hk i hi))
    _ ≤ A * (N.val:ℝ)^e * (12*R * (N.val:ℝ)^(a+d))^k :=
      mul_le_mul_of_nonneg_right (hc U) (by positivity)
    _ = _ := by rw [mul_pow,pow_add _ e,pow_mul]; ring

include hA hR hk hc hrow hm hm1 hd in
theorem fieldProducts_cost (U : GaugeField (N*2)) (f : Grassmann N →ₗ[ℂ] ℂ)
    (M : ℝ) (hM : 0 ≤ M) (hf : ∀ w : List (Component N),
      ‖f (word w)‖ ≤ ((Real.sqrt m)⁻¹)^w.length * M) :
    ‖f (fieldProductsPair (opposite N) Z s l c b U)‖ ≤
      ((A*(12*R)^k)^2 * (N.val:ℝ)^(2*(e+(a+d)*k))) * M := by
  have hr := zero_lt_one.trans_le hR
  refine (fieldProductsPair_bound (opposite N) Z hm hm1 hrow U f hf s l c b).trans
    (mul_le_mul_of_nonneg_right ?_ hM)
  have hh := fieldSum_cost (a:=a) s l c hR hk hc hm hd
  refine (mul_le_mul (hh (mirrorFineLinks U)) (hh U)
    (Finset.sum_nonneg fun i _ => by positivity) (by positivity)).trans_eq ?_
  rw [two_mul,pow_add]
  ring

variable (hZ : ∀ z i : Field, ¬ (z.fermionic ↔ i.fermionic) → Z z i = 0)
    (hs : ∀ i ∈ s, ∀ p ∈ l i, (p.1 3).val < N.val/2)
    (hb : ∀ i ∈ s, productParity (l i) = b)
    (hl : ∀ i ∈ s, ∀ U V : GaugeField (N*2),
      (∀ e ∈ boundaryEdges N ∪ positiveEdges N, U e = V e) → c i U = c i V)
    (hN : Even N.val) (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (hn : 393372 ≤ N.val)
    (hp : ((2*(e+(a+d)*k)+d+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ))

include hA hR hk hc hrow hm hm1 hd hZ hs hb hl hN hn hp in
theorem fieldProducts_sign (q : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ stripSites N,
      ‖stripResponse β hw (fieldProductsPair (opposite N) Z s l c b) x t‖ ≤
        C * Real.log (N.val:ℝ)^q / (N.val:ℝ)^4) :
    let V := massPartition (opposite N) (stripPath (weightLaw (wilsonFamily N β hw)) 1)
    2*m*_root_.deriv V m ≤ V m →
    ∃ z : ℂ, 0 ≤ z ∧ ‖z - expectation β w (fieldProductsPair (opposite N) Z s l c b)‖ ≤
      786744 * (A*(12*R)^k)^2 / (N.val:ℝ) +
        ((16*C) * (Real.log (N.val:ℝ)^q / (N.val:ℝ)) +
         (24576*C) * (Real.log (N.val:ℝ)^(2+q) / (N.val:ℝ))) := by
  intro V hV
  refine sign_criterion β hw _ (fieldProductsPair_tame (opposite N) Z s l c b)
    hm hm1 (sq_nonneg _) hd hp
    (fieldProducts_cost Z s l c b hA hR hk hc hrow hm hm1 hd) hn q hC hr ?_ hV
  rw [stripPath_one]
  exact heat_field_products_nonneg (opposite N) Z s l c b hZ hs hb hl hN β hw

end
end Paper.Reflection
