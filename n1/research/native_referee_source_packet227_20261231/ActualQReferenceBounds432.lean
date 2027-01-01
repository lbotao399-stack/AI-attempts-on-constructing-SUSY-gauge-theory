import ActualQReferenceLift432
import Mathlib.Tactic

/-! The exact canonical-power cancellation in a fixed q-reference.
This pays the raw coefficient growth once the original inverse-column
and fluctuation-unit bounds are registered. No cutoff-dependent
reference or state norm is used. -/
noncomputable section
open scoped BigOperators
open LatticeGap

namespace ChargeCalibration

theorem qref_power_cancel (a aq w ε : ℝ) (ha : 0<a) (hq : 0<aq) :
    a^(w-4)*(aq/a)^(w-4+ε) = aq^(w-4+ε)*a^(-ε) := by
  rw [Real.div_rpow hq.le ha.le]
  calc
    _ = aq^(w-4+ε)*(a^(w-4)/a^(w-4+ε)) := by ring
    _ = _ := by
      rw [← Real.rpow_sub ha,show w-4-(w-4+ε) = -ε by ring]

/-- Physical inverse column and per-slot units each consume half
of an arbitrarily prescribed epsilon. -/
theorem qref_power_bound (a aq w ε C D x y : ℝ)
    (ha : 0<a) (hq : 0<aq) (hC : 0≤C) (hD : 0≤D)
    (hx0 : 0≤x) (hy0 : 0≤y)
    (hx : x ≤ C*(aq/a)^(w-4+ε/2))
    (hy : y ≤ D*a^(-ε/2)) :
    a^(w-4)*x*y ≤ C*D*aq^(w-4+ε/2)*a^(-ε) := by
  have h := mul_le_mul hx hy hy0 (by positivity : 0 ≤ C*(aq/a)^(w-4+ε/2))
  calc
    _ ≤ a^(w-4)*((C*(aq/a)^(w-4+ε/2))*(D*a^(-ε/2))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ha.le _)
    _ = C*D*(a^(w-4)*(aq/a)^(w-4+ε/2))*a^(-ε/2) := by ring
    _ = _ := by
      rw [qref_power_cancel a aq w (ε/2) ha hq]
      have he : a^(-ε/2)*a^(-ε/2) = a^(-ε) := by
        rw [← Real.rpow_add ha]
        congr 1 <;> ring
      calc
        _ = C*D*aq^(w-4+ε/2)*(a^(-ε/2)*a^(-ε/2)) := by ring
        _ = _ := by rw [he]

/-- Actual Raw word coefficient is a linear read, with the original
free-algebra word order retained. -/
def coefficientRead (l : List Factor) : Raw →ₗ[ℂ] ℂ where
  toFun := coeff l
  map_add' := by intro x y; simp [coeff,map_add]
  map_smul' := by intro c x; simp [coeff,map_smul]

theorem basisRaw_coeff_bound {ι : Type*} [Fintype ι] (P : MinPairBasis ι)
    (c : ι → ℂ) (l : List Factor) :
    ‖coeff l (basisRaw P c)‖ ≤
      (∑ p, ‖coeff l (colorDotRaw (P.left p) (P.right p))‖)*‖c‖ := by
  let e := coefficientRead l
  change ‖e (basisRaw P c)‖ ≤ _
  unfold basisRaw
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  simp only [map_smul,smul_eq_mul,norm_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p _
  rw [mul_comm ‖c p‖]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm c p) (norm_nonneg _)

/-- Actual q-reference raw bound for one word coefficient, with
physical qReading and spin weights in their literal units. -/
theorem qref_raw_coefficient_bound {ι : Type*} [Fintype ι]
    (P : MinPairBasis ι) (E : (ι→ℂ) ≃ₗ[ℂ] (ι→ℂ))
    (M_inv : ℕ → Module.End ℂ (ι→ℂ)) (q d : ℕ)
    (a aq t h : ℝ) (nF nX : ℕ) (v : ι→ℂ) (l : List Factor)
    (ε C D : ℝ) (ha : 0<a) (hq : 0<aq) (ht : 0<t) (hh : 0<h)
    (hC : 0≤C) (hD : 0≤D)
    (hread : ‖E.symm (qReading M_inv q d a aq v)‖ ≤
      C*(aq/a)^((P.halfWeight:ℝ)/2-4+ε/2))
    (hunit : (t^nF*h^nX)⁻¹ ≤ D*a^(-ε/2)) :
    ‖coeff l (qRefRaw P E M_inv q d a aq t h nF nX v)‖ ≤
      ((∑ p, ‖coeff l (colorDotRaw (P.left p) (P.right p))‖)*C*D*
        aq^((P.halfWeight:ℝ)/2-4+ε/2))*a^(-ε) := by
  let w : ℝ := (P.halfWeight:ℝ)/2
  let K : ℝ := ∑ p, ‖coeff l (colorDotRaw (P.left p) (P.right p))‖
  let u : ℝ := (t^nF*h^nX)⁻¹
  let x : ℝ := ‖E.symm (qReading M_inv q d a aq v)‖
  let e := coefficientRead l
  have hK : 0≤K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hu : 0≤u := by dsimp [u]; positivity
  have ha' : 0 ≤ a^(w-4) := Real.rpow_nonneg ha.le _
  have hc := basisRaw_coeff_bound P
    (fun p => (u:ℂ)*E.symm (qReading M_inv q d a aq v) p) l
  have huNorm : ‖(fun p => (u:ℂ)*E.symm (qReading M_inv q d a aq v) p)‖ = u*x := by
    change ‖(u:ℂ) • E.symm (qReading M_inv q d a aq v)‖ = _
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
  rw [huNorm] at hc
  have hb := qref_power_bound a aq w ε C D x u ha hq hC hD (norm_nonneg _) hu hread hunit
  calc
    _ = a^(w-4) * ‖coeff l (basisRaw P
        (fun p => (u:ℂ)*E.symm (qReading M_inv q d a aq v) p))‖ := by
      change ‖e (qRefRaw P E M_inv q d a aq t h nF nX v)‖ = _
      unfold qRefRaw
      rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha']
    _ ≤ a^(w-4)*(K*(u*x)) := mul_le_mul_of_nonneg_left hc ha'
    _ = K*(a^(w-4)*x*u) := by ring
    _ ≤ K*(C*D*aq^(w-4+ε/2)*a^(-ε)) := mul_le_mul_of_nonneg_left hb hK
    _ = _ := by ring

end ChargeCalibration

#print axioms ChargeCalibration.qref_power_cancel
#print axioms ChargeCalibration.qref_power_bound
#print axioms ChargeCalibration.basisRaw_coeff_bound
#print axioms ChargeCalibration.qref_raw_coefficient_bound
