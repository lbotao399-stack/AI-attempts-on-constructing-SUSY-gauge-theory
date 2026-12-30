import MassGapBootstrap
import XuGap.EnergyDomain

/-!
# Polynomial and rapidly decreasing costs on the smooth energy domain

The input power for a rapidly decreasing operator depends only on
the desired output power, independently of the decay exponent.
All constants are uniform in the parameter of the energy resolution.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {D H : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [NormedSpace ℂ H] {P : Type*}

def PolynomialCost (E : P → EnergyPieces D H) (A : P → ℝ → Module.End ℂ D) : Prop :=
  ∀ r, ∃ (q p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w : P, ∀ K : ℝ, 1 ≤ K → ∀ u,
    (E w).p r (A w K u) ≤ C * K^p * (E w).p q u

def RapidCost (E : P → EnergyPieces D H) (A : P → ℝ → Module.End ℂ D) : Prop :=
  ∀ r, ∃ q, ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : P, ∀ K : ℝ, 1 ≤ K → ∀ u,
    K^d * (E w).p r (A w K u) ≤ C * (E w).p q u

variable {E : P → EnergyPieces D H} {A B : P → ℝ → Module.End ℂ D}

theorem polynomial_one (E : P → EnergyPieces D H) : PolynomialCost E 1 := by
  intro r
  refine ⟨r,0,1,zero_le_one,fun _ K _ u => ?_⟩
  simp

theorem PolynomialCost.mul (a : PolynomialCost E A) (b : PolynomialCost E B) :
    PolynomialCost E (A*B) := by
  intro r
  obtain ⟨s,p,C,hc,ha⟩ := a r
  obtain ⟨q,l,F,hf,hb⟩ := b s
  refine ⟨q,p+l,C*F,mul_nonneg hc hf,?_⟩
  intro w K hk u
  have hp := zero_lt_one.trans_le hk
  refine (ha w K hk (B w K u)).trans ((mul_le_mul_of_nonneg_left
    (hb w K hk u) (by positivity : 0 ≤ C*K^p)).trans_eq ?_)
  rw [pow_add]
  ring

theorem PolynomialCost.sub (a : PolynomialCost E A) (b : PolynomialCost E B) :
    PolynomialCost E (A-B) := by
  intro r
  obtain ⟨s,p,C,hc,ha⟩ := a r
  obtain ⟨q,l,F,hf,hb⟩ := b r
  refine ⟨max s q,max p l,C+F,add_nonneg hc hf,?_⟩
  intro w K hk u
  have hp := zero_lt_one.trans_le hk
  rw [Pi.sub_apply,Pi.sub_apply,LinearMap.sub_apply, add_mul,add_mul]
  refine (map_sub_le_add ((E w).p r) _ _).trans (add_le_add ((ha w K hk u).trans ?_)
    ((hb w K hk u).trans ?_))
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (le_max_left _ _)) hc)
      ((E w).mono (le_max_left _ _) u) (apply_nonneg _ _) (by positivity)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (le_max_right _ _)) hf)
      ((E w).mono (le_max_right _ _) u) (apply_nonneg _ _) (by positivity)

theorem RapidCost.polynomial (a : RapidCost E A) : PolynomialCost E A := by
  intro r
  obtain ⟨q,h⟩ := a r
  obtain ⟨C,hc,ha⟩ := h 0
  refine ⟨q,0,C,hc,?_⟩
  simpa only [pow_zero, one_mul, mul_one] using ha

theorem rapid_zero (E : P → EnergyPieces D H) : RapidCost E 0 := by
  intro r
  exact ⟨0,fun d => ⟨0, le_rfl,fun _ K _ u => by simp⟩⟩

theorem RapidCost.add (a : RapidCost E A) (b : RapidCost E B) : RapidCost E (A+B) := by
  intro r
  obtain ⟨s,hs⟩ := a r
  obtain ⟨q,hq⟩ := b r
  refine ⟨max s q,fun d => ?_⟩
  obtain ⟨C,hc,ha⟩ := hs d
  obtain ⟨F,hf,hb⟩ := hq d
  refine ⟨C+F,add_nonneg hc hf,?_⟩
  intro w K hk u
  have hp := zero_lt_one.trans_le hk
  rw [Pi.add_apply,Pi.add_apply,LinearMap.add_apply,add_mul]
  refine (mul_le_mul_of_nonneg_left (map_add_le_add ((E w).p r) _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add ((ha w K hk u).trans
    (mul_le_mul_of_nonneg_left ((E w).mono (le_max_left _ _) u) hc))
    ((hb w K hk u).trans (mul_le_mul_of_nonneg_left ((E w).mono (le_max_right _ _) u) hf))

theorem RapidCost.neg (a : RapidCost E A) : RapidCost E (-A) := by
  simpa only [RapidCost,Pi.neg_apply,LinearMap.neg_apply, map_neg_eq_map] using a

theorem PolynomialCost.mul_rapid (a : PolynomialCost E A) (b : RapidCost E B) :
    RapidCost E (A*B) := by
  intro r
  obtain ⟨s,p,C,hc,ha⟩ := a r
  obtain ⟨q,hq⟩ := b s
  refine ⟨q,fun d => ?_⟩
  obtain ⟨F,hf,hb⟩ := hq (d+p)
  refine ⟨C*F,mul_nonneg hc hf,?_⟩
  intro w K hk u
  have hp := zero_lt_one.trans_le hk
  refine (mul_le_mul_of_nonneg_left (ha w K hk (B w K u))
    (pow_nonneg hp.le d)).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (hb w K hk u) hc).trans_eq ?_)
  · rw [pow_add]
    ring
  · ring

theorem RapidCost.mul_polynomial (a : RapidCost E A) (b : PolynomialCost E B) :
    RapidCost E (A*B) := by
  intro r
  obtain ⟨s,hs⟩ := a r
  obtain ⟨q,p,F,hf,hb⟩ := b s
  refine ⟨q,fun d => ?_⟩
  obtain ⟨C,hc,ha⟩ := hs (d+p)
  refine ⟨C*F,mul_nonneg hc hf,?_⟩
  intro w K hk u
  have hp := zero_lt_one.trans_le hk
  apply le_of_mul_le_mul_left _ (pow_pos hp p)
  refine le_trans (le_of_eq ?_) ((ha w K hk (B w K u)).trans
    ((mul_le_mul_of_nonneg_left (hb w K hk u) hc).trans_eq ?_))
  · rw [pow_add]
    change _ * (_ * (E w).p r (A w K (B w K u))) = _
    ring
  · ring

theorem rapid_product_error {F G : P → ℝ → Module.End ℂ D}
    (a : PolynomialCost E A) (g : PolynomialCost E G)
    (ha : RapidCost E (A-F)) (hb : RapidCost E (B-G)) :
    RapidCost E (A*B-F*G) := by
  rw [show A*B-F*G = A*(B-G)+(A-F)*G by rw [mul_sub,sub_mul]; abel]
  exact (a.mul_rapid hb).add (ha.mul_polynomial g)

end XuGap
