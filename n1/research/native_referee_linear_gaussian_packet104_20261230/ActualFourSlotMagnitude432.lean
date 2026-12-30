import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
noncomputable section
open scoped BigOperators
namespace ActualFourSlotMagnitude432
/-- Four actual designated E creators at the true slot positions
provide the four small factors; all other actual slot occurrences
are paid by their ordinary bound. -/
theorem four_factors {I : Type*} [Fintype I] [DecidableEq I]
    (f : I→ℝ) (S : Finset I) (C e : ℝ)
    (h4 : S.card=4) (_hC : 0≤C) (he : 0≤e)
    (h0 : ∀ i,0≤f i) (hOrd : ∀ i,f i≤C) (hSmall : ∀ i∈S,f i≤e) :
    (∏ i,f i)≤e^4*C^(Fintype.card I-4) := by
  have ha : (∏ i∈S,f i)≤e^4 := by
    calc
      _≤∏ _∈S,e:=Finset.prod_le_prod (fun i _=>h0 i) hSmall
      _=_:=by rw [Finset.prod_const,h4]
  have hb : (∏ i∈Finset.univ \ S,f i)≤C^(Fintype.card I-4) := by
    calc
      _≤∏ _∈Finset.univ \ S,C:=Finset.prod_le_prod (fun i _=>h0 i) (fun i _=>hOrd i)
      _=_:=by rw [Finset.prod_const,Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,h4]
  calc
    _=(∏ i∈S,f i)*(∏ i∈Finset.univ \ S,f i) := by
      rw [mul_comm,Finset.prod_sdiff (Finset.subset_univ S)]
    _≤_:=mul_le_mul ha hb (Finset.prod_nonneg (fun i _=>h0 i)) (pow_nonneg he _)

/-- Each retained ordered creation-component expansion term has
the four-factor estimate. The actual finite Boolean subset index
has at most 2^k elements, so summed absolute cost keeps n^-8. -/
theorem sum_four_slot_masks (k : ℕ)
    (r : (Fin k→Bool)→ℝ) (A C E n : ℝ)
    (hA : 0≤A) (hC : 1≤C) (_hE : 0≤E) (_hn : 0<n)
    (hr : ∀ i, |r i|≤A*(E*n⁻¹^2)^4*C^(k-4)) :
    |∑ i,r i|≤A*E^4*n⁻¹^8*(2*C)^k := by
  have hCard : Fintype.card (Fin k→Bool)=2^k := by simp
  have hCpow : C^(k-4)≤C^k := pow_le_pow_right₀ hC (Nat.sub_le _ _)
  calc
    _≤∑ i,|r i|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ _i:(Fin k→Bool), A*(E*n⁻¹^2)^4*C^(k-4):=
      Finset.sum_le_sum (fun i _=>hr i)
    _=(2:ℝ)^k*(A*(E*n⁻¹^2)^4*C^(k-4)):=by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hCard]
      norm_cast
    _≤(2:ℝ)^k*(A*(E*n⁻¹^2)^4*C^k):=by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hCpow (by positivity)) (by positivity)
    _=_:=by rw [mul_pow]; ring

/-- The exact fixed support prefactor C_E^4 is reassigned to the
actual complete coefficient norm, not silently discarded. No
physical amplitude is divided. -/
theorem fixed_prefactor_rescale {I : Type*} [Fintype I]
    (c r : I→ℝ) (slots : I→ℕ) (D A h err : ℝ)
    (hD : 0<D)
    (hRead : ∀ i,|r i|≤(D*A)*h^(slots i))
    (hCoeff : (∑ i,|c i| * h^(slots i))≤err) :
    ∃ c' r' : I→ℝ,
       (∀ i,c' i*r' i=c i*r i) ∧
       (∀ i,|r' i|≤A*h^(slots i)) ∧
       (∑ i,|c' i| * h^(slots i))≤D*err := by
  refine ⟨fun i=>D*c i,fun i=>r i/D,?_,?_,?_⟩
  · intro i
    field_simp
  · intro i
    rw [abs_div,abs_of_pos hD]
    apply (div_le_iff₀ hD).2
    calc
      _≤(D*A)*h^(slots i):=hRead i
      _=_:=by ring
  · simp only [abs_mul,abs_of_pos hD]
    simp_rw [mul_assoc,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hCoeff hD.le

end ActualFourSlotMagnitude432
#print axioms ActualFourSlotMagnitude432.four_factors
#print axioms ActualFourSlotMagnitude432.sum_four_slot_masks
#print axioms ActualFourSlotMagnitude432.fixed_prefactor_rescale

