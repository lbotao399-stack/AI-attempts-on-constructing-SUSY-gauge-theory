import XuGap.Sprint30OrderedRows
import Mathlib.Tactic.Abel

/-! The two direct assignments in one common history. In the empty
auxiliary coefficient after the equation self correction, the only
other term is the distinct-hit pair. -/

noncomputable section
open MeasureTheory
namespace XuGap.Sprint30
open Ordered

variable {Ω Site E : Type*} [MeasurableSpace Ω] [Fintype Site]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : Measure Ω} {Z a C S J : ℝ}

namespace Register
variable (B : Register Ω Site E)

/-- Mean subtraction for the registered local pair. -/
theorem same_field (ha : 0 < a) (hZ : 0 < Z) (h : B.Estimates μ Z a C S J)
    (K W : Spin → Spin → ℂ) (hs : ∀ i j, W j i = -W i j)
    (i j : Spin) (f : Site → ℂ) (X Y : Ω → Row Site)
    (m : ℂ) {r L : ℝ} {z : ℂ} (hz : z ^ 2 = (a : ℂ))
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hra : a = r ^ 5) (hL : 0 ≤ L)
    (hy : Budget μ Z (fun ω =>
      ‖(a : ℂ) ^ 4 * contraction (gamma K W i j) f (X ω) (Y ω) - m‖ ^ 2 *
        ‖B.vacuum ω‖) (L * (a ^ 4 + r ^ 28)))
    (hm : AEStronglyMeasurable (fun ω => ‖((a : ℂ) ^ 4 *
      contraction (gamma K W i j) f (X ω) (Y ω) - m) • B.field ω‖) μ) :
    Budget μ Z (fun ω =>
      ‖(ordered a (z ^ 3) (z ^ 3) (gamma K W) i j f (X ω) (Y ω) - m) • B.field ω‖)
      (a * ((2 * L + 2 * (S + (2 + C ^ 2) * J)) / 2)) := by
  simp_rw [equations hz (gamma_skew K W hs)]
  obtain ⟨hc, hi⟩ := B.local_double ha hZ h
    (fun ω => (a : ℂ) ^ 4 * contraction (gamma K W i j) f (X ω) (Y ω))
    m hr hr1 hra hL hy hm
  exact ⟨hi, (div_le_iff₀ hZ).1 hc⟩

/-- For Y use the true component of the raw column, including its waves.
Both X and Y are evaluated on ω, as is the entire untouched field. -/
theorem same_field_raw (ha : 0 < a) (hZ : 0 < Z) (h : B.Estimates μ Z a C S J)
    (K W : Spin → Spin → ℂ) (hs : ∀ i j, W j i = -W i j)
    (i j : Spin) (f : Site → ℂ) (X Y : Ω → Row Site)
    (d : Copies) (n : ℕ) {R z b x y : ℝ}
    (hb : 0 < b) (hz : a = z ^ 2) (hR : 0 ≤ R)
    (hx : b * x = z ^ 4 * d.one n) (hy : b ^ 2 * y = z ^ 8 * d.two n)
    (he : Budget μ Z (fun ω =>
      ‖(z : ℂ) ^ 3 * contraction (gamma K W i j) f (X ω) (Y ω)‖ ^ 2 * ‖B.vacuum ω‖)
      (R * (y + x ^ 2)))
    (hm : AEStronglyMeasurable (fun ω =>
      ‖((z : ℂ) ^ 3 * contraction (gamma K W i j) f (X ω) (Y ω)) • B.field ω‖) μ) :
    Budget μ Z (fun ω =>
      ‖ordered a ((z : ℂ) ^ 3) 1 (gamma K W) i j f (X ω) (Y ω) • B.field ω‖)
      (a ^ 2 * ((R * (d.allowance n / b ^ 2) + 2 * (S + (2 + C ^ 2) * J)) / 2)) := by
  simp_rw [raw _ _ (gamma_skew K W hs)]
  obtain ⟨hc, hi⟩ := B.mixed_raw ha hZ h
    (fun ω => (z : ℂ) ^ 3 * contraction (gamma K W i j) f (X ω) (Y ω))
    d n hb hz hR hx hy he hm
  exact ⟨hi, (div_le_iff₀ hZ).1 hc⟩

end Register

/-- Keep the two original complementary fields, with the proper
subtractions on the respective hit sublists only. -/
def corrected (r s m n : ℂ) (U V D : E) : E :=
  (r • V + s • U + D) - (m • V + n • U)

theorem compose {r s : Ω → ℂ} {m n : ℂ} {U V D : Ω → E} {b c l : ℝ}
    (hr : Budget μ Z (fun ω => ‖(r ω - m) • V ω‖) b)
    (hs : Budget μ Z (fun ω => ‖(s ω - n) • U ω‖) c)
    (hd : Budget μ Z (fun ω => ‖D ω‖) l)
    (hm : AEStronglyMeasurable (fun ω =>
      ‖corrected (r ω) (s ω) m n (U ω) (V ω) (D ω)‖) μ) :
    Budget μ Z (fun ω => ‖corrected (r ω) (s ω) m n (U ω) (V ω) (D ω)‖)
      (b + c + l) := by
  apply ((hr.add hs).add hd).majorize hm (fun _ => norm_nonneg _)
  intro ω
  have h : corrected (r ω) (s ω) m n (U ω) (V ω) (D ω) =
      (r ω - m) • V ω + (s ω - n) • U ω + D ω := by
    unfold corrected
    rw [sub_smul, sub_smul]
    abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

/-- Sharp obstruction at the critical exponent. Even a mean-zero
multiplier and a mean-zero field can have a nonvanishing product.
These are two equal-weight histories, not an asserted gauge law. -/
theorem critical_pair {a : ℝ} (ha : 0 < a) :
    (a + (-a)) / 2 = 0 ∧
    (a⁻¹ + (-a⁻¹)) / 2 = 0 ∧
    (a ^ 2 + (-a) ^ 2) / 2 = a ^ 2 ∧
    a ^ 2 * ((a⁻¹) ^ 2 + (-a⁻¹) ^ 2) / 2 = 1 ∧
    (a * a⁻¹ + (-a) * (-a⁻¹)) / 2 = 1 := by
  have h := mul_inv_cancel₀ ha.ne'
  refine ⟨by ring, by ring, by ring, ?_, ?_⟩
  · calc
      _ = (a * a⁻¹) ^ 2 := by ring
      _ = 1 := by rw [h, one_pow]
  · rw [neg_mul_neg, h]
    norm_num

end XuGap.Sprint30

#print axioms XuGap.Sprint30.Register.same_field
#print axioms XuGap.Sprint30.Register.same_field_raw
#print axioms XuGap.Sprint30.compose
#print axioms XuGap.Sprint30.critical_pair
