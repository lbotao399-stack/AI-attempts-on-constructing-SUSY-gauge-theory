import HeatVacuum
import TracePower

/-!
# Weighted selection of the physical energy in Xu D.6
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

theorem heat_peak {f : ℝ → ℝ} {A B : ℝ} (ha : 0 < A)
    (hb : ∀ x, 1 ≤ x → f x ≤ B) (bad : ∃ x, 1 ≤ x ∧ 2*A < f x) :
    ∃ T, 1 ≤ T ∧ A < f T ∧ ∀ K, 1 ≤ K → f K ≤ 2*f T := by
  let s := f '' Ici 1
  have bound : BddAbove s := by
    refine ⟨B,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hb x hx
  obtain ⟨x,hx,e⟩ := bad
  have hx' : f x ∈ s := ⟨x,hx,rfl⟩
  have m := e.trans_le (le_csSup bound hx')
  obtain ⟨_,⟨T,ht,rfl⟩,u⟩ := exists_lt_of_lt_csSup (s := s) ⟨f x,hx'⟩
    (show sSup s / 2 < sSup s by linarith)
  refine ⟨T,ht,by linarith,fun K hk => ?_⟩
  exact (le_csSup bound (show f K ∈ s from ⟨K,hk,rfl⟩)).trans (by linarith)

theorem heat_crude_tail {C N δ : ℝ} {b : ℕ}
    (gap : 4*(N+δ) < (b:ℝ)) :
    ∀ᶠ t : ℝ in atTop, C * Real.exp (N*t) ≤ Real.exp (-δ*t) * Real.exp (t/4)^b := by
  have h := (trace_exponential (show N+δ-(b:ℝ)/4 < 0 by linarith)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with t ht
  rw [← Real.exp_nat_mul,← Real.exp_add,← div_le_one (Real.exp_pos _),
    mul_div_assoc,← Real.exp_sub]
  convert ht.le using 2
  congr 1
  ring

variable {R : ℝ → ℝ → H →L[ℂ] H} {C N δ : ℝ} {m b : ℕ}

def heatGrowth (R : ℝ → ℝ → H →L[ℂ] H) (C N : ℝ) (m : ℕ) : Prop :=
  0 ≤ C ∧ ∀ᶠ t in atTop, ∀ K : ℝ, 1 ≤ K →
    ‖R t K‖ ≤ C * Real.exp (N*t) * K^m

def heatSelection (R : ℝ → ℝ → H →L[ℂ] H) (δ : ℝ) (b : ℕ) (t T : ℝ) : Prop :=
  0 ≤ t ∧ 1 ≤ T ∧ T ≤ Real.exp (t/4) ∧ Real.exp (-δ*t) < ‖R t T‖ ∧
    ∀ x : ℝ, 1 ≤ x → ‖R t (x*T)‖ ≤ 2 * ‖R t T‖ * x^b

omit [CompleteSpace H] in
theorem heat_select_above (h : heatGrowth R C N m) (gap : 4*(N+δ) < (b:ℝ)) :
    ∀ᶠ t in atTop, ∀ ε : ℝ, Real.exp (-δ*t) ≤ ε →
    (∃ K : ℝ, 1 ≤ K ∧ 2 * ε * K^(m+b) < ‖R t K‖) →
    ∃ T, heatSelection R δ (m+b) t T ∧ ε * T^(m+b) < ‖R t T‖ := by
  have hc := h.1
  filter_upwards [h.2,eventually_ge_atTop 0,heat_crude_tail (C := C) gap] with t ht hp hu
  intro ε he bad
  have ep := (Real.exp_pos _).trans_le he
  let f (K : ℝ) := ‖R t K‖ / K^(m+b)
  have hK (K : ℝ) (hk : 1 ≤ K) : f K ≤ C * Real.exp (N*t) := by
    have hk' := zero_lt_one.trans_le hk
    exact (div_le_iff₀ (by positivity : 0 < K^(m+b))).mpr ((ht K hk).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (Nat.le_add_right m b)) (by positivity)))
  obtain ⟨K,hk,hbad⟩ := bad
  have kp := zero_lt_one.trans_le hk
  obtain ⟨T,hT,u,k⟩ := heat_peak ep hK
    ⟨K,hk,(lt_div_iff₀ (by positivity : 0 < K^(m+b))).mpr hbad⟩
  have tp := zero_lt_one.trans_le hT
  have a := (lt_div_iff₀ (by positivity : 0 < T^(m+b))).mp u
  refine ⟨T,⟨hp,hT,?_,?_,?_⟩,a⟩
  · by_contra! hh
    have hb := hu.trans (mul_le_mul he
      (pow_le_pow_left₀ (Real.exp_pos _).le hh.le b) (by positivity) ep.le)
    have v := (ht T hT).trans (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ T^m))
    rw [pow_add,mul_comm (T^m),← mul_assoc] at a
    exact (not_le_of_gt a) v
  · exact lt_of_le_of_lt (he.trans (le_mul_of_one_le_right ep.le
      (one_le_pow₀ hT))) a
  intro x hx
  have xp := zero_lt_one.trans_le hx
  have v := (div_le_iff₀ (by positivity : 0 < (x*T)^(m+b))).mp (k (x*T) (one_le_mul_of_one_le_of_one_le hx hT))
  refine v.trans_eq ?_
  unfold f
  rw [mul_pow]
  field_simp
  ring

omit [CompleteSpace H] in
theorem heat_select (h : heatGrowth R C N m) (gap : 4*(N+δ) < (b:ℝ)) :
    ∀ᶠ t in atTop, (∃ K : ℝ, 1 ≤ K ∧ 2 * Real.exp (-δ*t) * K^(m+b) < ‖R t K‖) →
      ∃ T, heatSelection R δ (m+b) t T := by
  filter_upwards [heat_select_above h gap] with t ht
  intro bad
  obtain ⟨T,hT,_⟩ := ht _ le_rfl bad
  exact ⟨T,hT⟩

#print axioms XuGap.EnergyUnits.heat_select_above
#print axioms XuGap.EnergyUnits.heat_peak
#print axioms XuGap.EnergyUnits.heat_crude_tail
#print axioms XuGap.EnergyUnits.heat_select

end EnergyUnits
end XuGap
