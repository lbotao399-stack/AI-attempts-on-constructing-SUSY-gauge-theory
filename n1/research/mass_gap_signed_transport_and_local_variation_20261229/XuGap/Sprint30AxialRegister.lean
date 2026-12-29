import XuGap.Sprint30HistoryTransfer
import XuGap.Sprint30ExternalCopies
import Mathlib.Analysis.Complex.Basic

/-! Registration of one spin block of the physical, untouched axial field.
Site is the microscopic lattice. E is the Hilbert space of all retained
coefficients at the observation level. -/

noncomputable section
open MeasureTheory
namespace XuGap.Sprint30

variable {Ω Site E : Type*} [MeasurableSpace Ω] [Fintype Site]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- 'plusMinus' is the occupied, source-ordered coefficient with the
two specified spin slots at one site and colour. 'coefficient' contains
a f(ax) times the ordered spin entry of the fitted skew matrix. -/
structure Register (Ω Site E : Type*) [NormedAddCommGroup E] where
  coefficient : Site → ℂ
  vacuum : Ω → E
  plusMinus : Ω → Site × Fin 3 → E
  readings : Ω → Axial (Site × Fin 3)
  complete : ∀ ω, (readings ω).p = ‖vacuum ω‖
  weight : ∀ ω i, (readings ω).w i = ‖coefficient i.1‖

namespace Register
variable (B : Register Ω Site E)

/-- Field order has one minus sign on the centered pair. -/
def field (ω : Ω) : E :=
  ∑ i : Site × Fin 3, (-B.coefficient i.1) • B.plusMinus ω i

/-- Pinned inputs from Squares (8),(9) and Variation §3. Both integrals
are unmultiplied, in particular the signed one. -/
structure Estimates (μ : Measure Ω) (Z a C S J : ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ (B.readings ω).square
  squares : ∀ ω, ‖B.field ω‖ ≤
    Real.sqrt ((B.readings ω).p * (B.readings ω).square) + C * (B.readings ω).diagonal
  signed : Budget μ Z (fun ω => a ^ 2 * (B.readings ω).signed) S
  joint : Budget μ Z (fun ω => a ^ 2 * (B.readings ω).joint) J

variable {μ : Measure Ω} {Z a C S J v : ℝ}

theorem apply_scalar (ha : 0 < a) (hZ : 0 < Z) (h : B.Estimates μ Z a C S J)
    (u : Ω → ℂ)
    (hu : Budget μ Z (fun ω => ‖u ω‖ ^ 2 * ‖B.vacuum ω‖) (a ^ 4 * v))
    (hm : AEStronglyMeasurable (fun ω => ‖u ω • B.field ω‖) μ) :
    (∫ ω, ‖u ω • B.field ω‖ ∂μ) / Z ≤ a * ((v + 2 * (S + (2 + C ^ 2) * J)) / 2) ∧
    Integrable (fun ω => ‖u ω • B.field ω‖) μ := by
  have hp : Budget μ Z (fun ω => ‖u ω‖ ^ 2 * (B.readings ω).p) (a ^ 4 * v) := by
    simp_rw [B.complete]
    exact hu
  have heq : (fun ω => ‖u ω • B.field ω‖) =
      fun ω => |‖u ω‖ * ‖B.field ω‖| := by
    funext ω
    rw [norm_smul, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [heq] at hm ⊢
  exact untouched ha hZ (fun _ => norm_nonneg _) h.nonneg h.squares h.signed h.joint hp hm

/-- Local (10) and the post-restoration variance estimate of Local §5,
before weakening its power to the headline exponent. Here r = a^(1/5). -/
theorem local_double (ha : 0 < a) (hZ : 0 < Z) (h : B.Estimates μ Z a C S J)
    (Y : Ω → ℂ) (m : ℂ) {r L : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hra : a = r ^ 5) (hL : 0 ≤ L)
    (hy : Budget μ Z (fun ω => ‖Y ω - m‖ ^ 2 * ‖B.vacuum ω‖)
      (L * (a ^ 4 + r ^ 28)))
    (hm : AEStronglyMeasurable (fun ω => ‖(Y ω - m) • B.field ω‖) μ) :
    (∫ ω, ‖(Y ω - m) • B.field ω‖ ∂μ) / Z ≤
      a * ((2 * L + 2 * (S + (2 + C ^ 2) * J)) / 2) ∧
    Integrable (fun ω => ‖(Y ω - m) • B.field ω‖) μ := by
  apply B.apply_scalar ha hZ h (fun ω => Y ω - m) _ hm
  refine ⟨hy.integrable, hy.cap.trans (mul_le_mul_of_nonneg_right ?_ hZ.le)⟩
  have h28 : r ^ 28 ≤ a ^ 4 := by
    rw [hra, ← pow_mul]
    exact pow_le_pow_of_le_one hr hr1 (by decide)
  linarith only [mul_le_mul_of_nonneg_left h28 hL]

/-- One raw slot on the hit field, with the local equation in the other
slot. The fixed auxiliary component e is kept in its own exterior copy.
R is the fixed terminal restoration cost, b the square root of a_t. -/
theorem mixed_raw (ha : 0 < a) (hZ : 0 < Z) (h : B.Estimates μ Z a C S J)
    (e : Ω → ℂ) (d : Copies) (i : ℕ) {R z b x y : ℝ}
    (hb : 0 < b) (hz : a = z ^ 2) (hR : 0 ≤ R)
    (hx : b * x = z ^ 4 * d.one i) (hy : b ^ 2 * y = z ^ 8 * d.two i)
    (he : Budget μ Z (fun ω => ‖e ω‖ ^ 2 * ‖B.vacuum ω‖) (R * (y + x ^ 2)))
    (hm : AEStronglyMeasurable (fun ω => ‖e ω • B.field ω‖) μ) :
    (∫ ω, ‖((a : ℂ) * e ω) • B.field ω‖ ∂μ) / Z ≤
      a ^ 2 * ((R * (d.allowance i / b ^ 2) + 2 * (S + (2 + C ^ 2) * J)) / 2) ∧
    Integrable (fun ω => ‖((a : ℂ) * e ω) • B.field ω‖) μ := by
  have hu : Budget μ Z (fun ω => ‖e ω‖ ^ 2 * ‖B.vacuum ω‖)
      (a ^ 4 * (R * (d.allowance i / b ^ 2))) := by
    refine ⟨he.integrable, he.cap.trans (mul_le_mul_of_nonneg_right ?_ hZ.le)⟩
    rw [hz, mul_left_comm ((z ^ 2) ^ 4)]
    exact mul_le_mul_of_nonneg_left (d.restore_units hb i hx hy) hR
  obtain ⟨hbnd, hi⟩ := B.apply_scalar ha hZ h e hu hm
  have heq : (fun ω => ‖((a : ℂ) * e ω) • B.field ω‖) =
      fun ω => a * ‖e ω • B.field ω‖ := by
    funext ω
    rw [mul_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  rw [heq, integral_const_mul, mul_div_assoc, pow_two a, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hbnd ha.le, hi.const_mul a⟩

end Register
end XuGap.Sprint30

#print axioms XuGap.Sprint30.Register.apply_scalar
#print axioms XuGap.Sprint30.Register.local_double
#print axioms XuGap.Sprint30.Register.mixed_raw
