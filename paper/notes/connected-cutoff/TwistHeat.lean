import TwistedReading
import TwistedMinor
import MinorRatio

/-! # Uniform angular heat comparison paid by the massive vacuum -/
set_option maxHeartbeats 410000
set_option maxRecDepth 6000
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff Reflection
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField (N*2))

def twistedInsertion (N : ℕ+) (z : ℂ) : Grassmann N :=
  gaussianOn (onSpin chargeConj * twistedPhase N (z/(1-z)))

theorem twist_perturbation (h : Regular (fermionLinks U)) (z : ℂ) {m : ℝ}
    (hn : ‖z‖ = m) (hm : 0 < m) (hm1 : m ≤ 1) (hz : z ≠ 1)
    (E : FieldOp N) :
    let a := (‖1-z‖:ℂ)^(6*N.val^4)
    let g := twistedInsertion N z
    ‖a * amplitude cut (fermionLinks U) g‖ ≤ ‖gluinoIntegral cut (fermionLinks U) m 0‖ ∧
    ‖a * perturbed cut U E g - a * amplitude cut (fermionLinks U) g‖ ≤
      (Real.exp (insertionCost (Real.sqrt (m/2))⁻¹ E) - 1) *
        ‖gluinoIntegral cut (fermionLinks U) m 0‖ := by
  intro a g
  let M := onSpin chargeConj * (overlap cut (fermionLinks U) + twistedPhase N (z/(1-z)))
  let f : Grassmann N →ₗ[ℂ] ℂ :=
    (a / massIntegral N) • (berezinOn ∘ₗ LinearMap.mulLeft ℂ (gaussianOn M))
  have fe (X : Grassmann N) : f X = (a / massIntegral N) * berezinOn (gaussianOn M * X) := rfl
  have hf (l : List (Component N)) :
      ‖f (word l)‖ ≤ (Real.sqrt (m/2))⁻¹ ^ l.length * ‖gluinoIntegral cut (fermionLinks U) m 0‖ := by
    rw [fe,div_mul_eq_mul_div,mul_div_assoc,norm_mul]
    have ha : ‖a‖ = ‖1-z‖^(6*N.val^4) := by
      unfold a
      rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
    rw [ha]
    exact twisted_minor_bound cut _ h z hn hm hm1 hz l
  have hh : f 1 = a * amplitude cut (fermionLinks U) g := by
    rw [fe,mul_one,div_mul_eq_mul_div,mul_div_assoc]
    exact (pairGenerating_shift cut _ z hz).symm.trans (pairGenerating_physical cut _ h z hz)
  have hk : f (gaussianOn E) = a * perturbed cut U E g := by
    have hpert : perturbed cut U E g =
        berezinOn (gaussianOn (pairForm cut U + E) * g) / massIntegral N := rfl
    rw [fe,hpert,div_mul_eq_mul_div,← mul_div_assoc,← gaussian_add]
    unfold g twistedInsertion M
    rw [← gaussian_add,mul_add,add_right_comm,pairForm]
  have hv := hf []
  have hb := gaussian_perturb_word_bound f hf (by positivity) (norm_nonneg _) E []
  simp only [word,List.map_nil,List.prod_nil,List.length_nil,pow_zero,mul_one,one_mul,
    map_sub,hk,hh] at hv hb
  exact ⟨hv,hb⟩

theorem twisted_heat_bound (h : Regular (fermionLinks U)) (p b : ℕ)
    {m : ℝ} (hm : 0 < m) (hm1 : m < 1) (hb : (m/2)⁻¹ ≤ (N.val:ℝ)^b)
    (hp : ((p+b+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ)) (θ : ℝ) :
    let z := polarMass m θ
    ‖(‖1-z‖:ℂ)^(6*N.val^4) * heatReading cut U (twistedInsertion N z) -
        axialMass cut (fermionLinks U) m θ‖ ≤
        (Real.exp (196686/(N.val:ℝ)^(p+1)) - 1) * ‖gluinoIntegral cut (fermionLinks U) m 0‖ := by
  intro z
  let E := minorHeatError cut U (8 * Real.log (N.val:ℝ)^2)
  have hd := all_orders_heat_bound cut U h p
    (le_trans (Nat.cast_le.mpr (show p+7 ≤ p+b+9 by omega)) hp)
  have he : insertionCost (Real.sqrt (m/2))⁻¹ E ≤ 72 / (N.val:ℝ)^(p+1) :=
    minor_schedule_bound cut U h p b (by positivity : 0 < m/2) hb hp
  obtain ⟨hu,hv⟩ := twist_perturbation cut U h z (polarMass_norm hm.le θ) hm hm1.le
    (polarMass_ne_one hm.le hm1 θ) E
  have ht := heat_simultaneous (B:=1) (t:=insertionCost (Real.sqrt (m/2))⁻¹ E)
    (v:=(‖1-z‖:ℂ)^(6*N.val^4) * perturbed cut U E (twistedInsertion N z)) hd
    (hu.trans_eq (one_mul _).symm) (by
    rw [one_mul]; exact hv)
  rw [one_mul] at ht
  rw [axialMass_physical cut _ h hm.le hm1,heatReading,mul_left_comm]
  refine ht.trans ?_
  refine mul_le_mul_of_nonneg_right (sub_le_sub (Real.exp_le_exp.mpr ?_) le_rfl) (norm_nonneg _)
  exact (add_le_add le_rfl he).trans_eq (by ring)

end
end Paper.Occupied
