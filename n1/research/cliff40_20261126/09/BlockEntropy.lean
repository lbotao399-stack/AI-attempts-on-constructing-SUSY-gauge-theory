import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Finite numerical reductions for the same-V near-minimum entropy
argument. The actual periodic cuts, finite target nets, essential
infima, independence of primitive Haar variables and physical
Pfaffian/body bounds are provided in the analytic proof. -/
namespace BlockEntropy
open scoped BigOperators

/-- Averaging shifted tile partitions: a per-term crossing probability
bound and its nonnegative range cap give a GOOD deterministic shift.
The shifts need not depend on physical field values. -/
theorem crossing_shift_exists {ι κ : Type*} (S : Finset ι) (hS : S.Nonempty)
    (T : Finset κ) (p C : ℝ) (hp : 0 ≤ p)
    (r : κ → ℝ) (cross : ι → κ → ℝ)
    (hr : ∀ t ∈ T, 0 ≤ r t)
    (hc : ∀ t ∈ T, ∑ s ∈ S, cross s t ≤ p*(S.card:ℝ))
    (hC : ∑ t ∈ T, r t ≤ C) :
    ∃ s ∈ S, ∑ t ∈ T, r t*cross s t ≤ p*C := by
  have hsum : (∑ s ∈ S, ∑ t ∈ T, r t*cross s t) ≤ (S.card:ℝ)*(p*C) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ t ∈ T, r t*(∑ s ∈ S, cross s t) := by simp_rw [Finset.mul_sum]
      _ ≤ ∑ t ∈ T, r t*(p*(S.card:ℝ)) := Finset.sum_le_sum fun t ht =>
        mul_le_mul_of_nonneg_left (hc t ht) (hr t ht)
      _ = (∑ t ∈ T, r t)*(p*(S.card:ℝ)) := by rw [Finset.sum_mul]
      _ ≤ C*(p*(S.card:ℝ)) := mul_le_mul_of_nonneg_right hC (mul_nonneg hp (by positivity))
      _ = _ := by ring
  by_contra h
  push Not at h
  have ht := Finset.sum_lt_sum_of_nonempty hS h
  rw [Finset.sum_const, nsmul_eq_mul] at ht
  exact (not_lt_of_ge hsum) (by simpa using ht)

/-- The literal 16R0/ell crossing probability and 64R0 C/e tile-side
choice pay at most e N/4 boundary-crossing energy. -/
theorem crossing_invoice (R C e ell N : ℝ)
    (_hR : 0 ≤ R) (_hC : 0 ≤ C) (he : 0 < e) (hell : 0 < ell)
    (hN : 0 ≤ N) (hsize : 64*R*C/e ≤ ell) :
    (16*R/ell)*(C*N) ≤ e*N/4 := by
  have hh : 64*R*C ≤ ell*e := (div_le_iff₀ he).1 hsize
  have h0 : 16*R*C/ell ≤ e/4 := by
    apply (div_le_iff₀ hell).2
    linarith
  calc
    _ = (16*R*C/ell)*N := by ring
    _ ≤ (e/4)*N := mul_le_mul_of_nonneg_right h0 hN
    _ = _ := by ring

/-- Actual uniform target net: a sublevel at a nearby center survives
both the action displacement and the essential-infimum displacement. -/
theorem near_minimum_net (H Hj m mj t : ℝ)
    (hH : |H-Hj| ≤ t/4) (hm : |m-mj| ≤ t/4)
    (htrial : Hj ≤ mj+t/2) :
    H ≤ m+t := by
  have u := (abs_le.mp hH).2
  have v := (abs_le.mp hm).1
  linarith

/-- Finite disjoint tile sublevel event. The crossing energy is kept
as a paid nonnegative excess, not silently discarded from the
original physical action. -/
theorem tile_sublevel {ι : Type*} (S : Finset ι)
    (H m n : ι → ℝ) (e N C mA : ℝ)
    (hH : ∀ i ∈ S, H i ≤ m i+e*n i/4)
    (hn : ∑ i ∈ S, n i = N)
    (hC : C ≤ e*N/4)
    (hm : ∑ i ∈ S, m i ≤ mA) :
    (∑ i ∈ S, H i)+C ≤ mA+e*N/2 := by
  have h := Finset.sum_le_sum hH
  simp_rw [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum] at h
  rw [hn] at h
  linarith

/-- Each nonempty tile spends one entropy factor. With b≤1 and at
most N such tiles, the independent product mass is at least b^N. -/
theorem tile_product_entropy {ι : Type*} (S : Finset ι)
    (b : ℝ) (w : ι → ℝ) (N : ℕ)
    (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hw : ∀ i ∈ S, b ≤ w i)
    (hcard : S.card ≤ N) :
    b^N ≤ ∏ i ∈ S, w i := by
  calc
    _ ≤ b^S.card := pow_le_pow_of_le_one hb hb1 hcard
    _ = ∏ _i ∈ S, b := (Finset.prod_const b).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hb) hw

/-- Numerator and denominator at the SAME rough target and local
essential minimum m. The exterior comparison exp B multiplies the
normalized tail, and the extensive minimum m cancels exactly. -/
theorem normalized_excess_tail (F b Q T β m e C B : ℝ) (N : ℕ)
    (hF : 0 < F) (hb : 0 < b)
    (hQ : F*Real.exp (-β*(m+e*N/2)-C*N)*b^N ≤ Q)
    (hT : T ≤ F*Real.exp (-β*(m+e*N)+C*N)) :
    Real.exp B * (T/Q) ≤
      Real.exp (-β*e*N/2 + (2*C+Real.log (1/b))*N+B) := by
  let u := -β*(m+e*(N:ℝ))+C*(N:ℝ)
  let v := -β*(m+e*(N:ℝ)/2)-C*(N:ℝ)
  have hlow : 0 < F*Real.exp v*b^N :=
    mul_pos (mul_pos hF (Real.exp_pos _)) (pow_pos hb _)
  have hQpos : 0 < Q := hlow.trans_le hQ
  have hratio : T/Q ≤ (F*Real.exp u)/(F*Real.exp v*b^N) := by
    apply (div_le_div_iff₀ hQpos hlow).2
    calc
      _ ≤ (F*Real.exp u)*(F*Real.exp v*b^N) :=
        mul_le_mul_of_nonneg_right hT hlow.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ (mul_pos hF (Real.exp_pos _)).le
  have hpow : b^N = Real.exp ((N:ℝ)*Real.log b) := by
    rw [Real.exp_nat_mul,Real.exp_log hb]
  calc
    _ ≤ Real.exp B*((F*Real.exp u)/(F*Real.exp v*b^N)) :=
      mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le
    _ = Real.exp B*(Real.exp u/(Real.exp (v+(N:ℝ)*Real.log b))) := by
      rw [hpow, mul_assoc, ← Real.exp_add]
      have hne : F ≠ 0 := ne_of_gt hF
      field_simp [hne,ne_of_gt (Real.exp_pos (v+(N:ℝ)*Real.log b))]
    _ = _ := by
      rw [← Real.exp_sub,← Real.exp_add,one_div,Real.log_inv]
      congr 1
      unfold u v
      ring

#print axioms crossing_shift_exists
#print axioms crossing_invoice
#print axioms near_minimum_net
#print axioms tile_sublevel
#print axioms tile_product_entropy
#print axioms normalized_excess_tail
end BlockEntropy
