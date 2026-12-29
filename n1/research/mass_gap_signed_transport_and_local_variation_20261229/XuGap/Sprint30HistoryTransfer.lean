import XuGap.Sprint30AxialSquare
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Transfer of a vacuum variance or a copied external square to the
absolute history norm of the still present axial field. -/

noncomputable section
open MeasureTheory
namespace XuGap.Sprint30

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Z a b c : ℝ} {f g : Ω → ℝ}

/-- The integral includes the original positive law. The single
denominator is external to every history, including saturated ones. -/
structure Budget (μ : Measure Ω) (Z : ℝ) (f : Ω → ℝ) (b : ℝ) : Prop where
  integrable : Integrable f μ
  cap : (∫ ω, f ω ∂μ) ≤ b * Z

namespace Budget

theorem add (hf : Budget μ Z f b) (hg : Budget μ Z g c) :
    Budget μ Z (fun ω => f ω + g ω) (b + c) := by
  refine ⟨hf.integrable.add hg.integrable, ?_⟩
  rw [integral_add hf.integrable hg.integrable, add_mul]
  exact add_le_add hf.cap hg.cap

theorem mul (hf : Budget μ Z f b) (ha : 0 ≤ a) :
    Budget μ Z (fun ω => a * f ω) (a * b) := by
  refine ⟨hf.integrable.const_mul a, ?_⟩
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hf.cap ha

theorem majorize (hf : Budget μ Z f b) (hm : AEStronglyMeasurable g μ)
    (hg : ∀ ω, 0 ≤ g ω) (hle : ∀ ω, g ω ≤ f ω) : Budget μ Z g b := by
  have hi := hf.integrable.mono' hm (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg ω)]
    exact hle ω)
  exact ⟨hi, (integral_mono hi hf.integrable hle).trans hf.cap⟩

theorem unscale (ha : 0 < a) (h : Budget μ Z (fun ω => a * f ω) (a * b)) :
    Budget μ Z f b := by
  have hi := h.integrable.const_mul a⁻¹
  have hh := h.cap
  rw [integral_const_mul, mul_assoc] at hh
  exact ⟨by simpa only [inv_mul_cancel_left₀ ha.ne'] using hi,
    le_of_mul_le_mul_left hh ha⟩

end Budget

/-- Young's inequality with no division even when p is zero. -/
theorem weighted_young {u t p A r : ℝ} (hp : 0 ≤ p) (hA : 0 ≤ A)
    (ht : t ^ 2 ≤ p * A) :
    2 * r * (u * t) ≤ u ^ 2 * p + r ^ 2 * A := by
  have h : (r * (u * t)) ^ 2 ≤ (u ^ 2 * p) * (r ^ 2 * A) := by
    calc
      _ = (r * u) ^ 2 * t ^ 2 := by ring
      _ ≤ (r * u) ^ 2 * (p * A) := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
      _ = _ := by ring
  have h1 := mul_nonneg (sq_nonneg u) hp
  have h2 := mul_nonneg (sq_nonneg r) hA
  by_contra! hn
  have h3 : u ^ 2 * p + r ^ 2 * A < 2 * (r * (u * t)) := by linarith
  have h4 := pow_lt_pow_left₀ h3 (add_nonneg h1 h2) (by decide : (2:ℕ) ≠ 0)
  nlinarith only [h4, h, sq_nonneg (u ^ 2 * p - r ^ 2 * A)]

/-- a² times the integrated energy is bounded. The multiplier has
vacuum second moment of size a⁴. Both are read on the same history. -/
theorem transfer {p A u t : Ω → ℝ} {v k : ℝ}
    (ha : 0 < a) (hZ : 0 < Z)
    (hp : ∀ ω, 0 ≤ p ω) (hA : ∀ ω, 0 ≤ A ω)
    (ht : ∀ ω, t ω ^ 2 ≤ p ω * A ω)
    (hu : Budget μ Z (fun ω => u ω ^ 2 * p ω) (a ^ 4 * v))
    (he : Budget μ Z (fun ω => a ^ 2 * A ω) k)
    (hm : AEStronglyMeasurable (fun ω => |u ω * t ω|) μ) :
    (∫ ω, |u ω * t ω| ∂μ) / Z ≤ a * ((v + k) / 2) ∧
    Integrable (fun ω => |u ω * t ω|) μ := by
  have hb := hu.add (he.mul (sq_nonneg (a ^ 2)))
  have hh : Budget μ Z (fun ω => (2 * a ^ 3) * |u ω * t ω|)
      ((2 * a ^ 3) * (a * ((v + k) / 2))) := by
    rw [show (2 * a ^ 3) * (a * ((v + k) / 2)) = a ^ 4 * v + (a ^ 2) ^ 2 * k by ring]
    apply hb.majorize (hm.const_mul _)
    · intro ω
      positivity
    intro ω
    have h := weighted_young (u := |u ω|) (t := |t ω|) (r := a ^ 3)
      (hp ω) (hA ω) (by rw [sq_abs]; exact ht ω)
    rw [sq_abs, ← abs_mul] at h
    linarith only [h]
  have h := Budget.unscale (by positivity : 0 < 2 * a ^ 3) hh
  exact ⟨(div_le_iff₀ hZ).2 h.cap, h.integrable⟩

variable {ι : Type*} [Fintype ι]

/-- Assemble the two signed estimates *after* integration. There is
deliberately no absolute value on the connected contribution. -/
theorem axial_energy {s : Ω → Axial ι} {C S J : ℝ}
    (hs : Budget μ Z (fun ω => a ^ 2 * (s ω).signed) S)
    (hj : Budget μ Z (fun ω => a ^ 2 * (s ω).joint) J) :
    Budget μ Z (fun ω => a ^ 2 * (s ω).energy C) (2 * (S + (2 + C ^ 2) * J)) := by
  have h := (hs.add (hj.mul (by positivity : 0 ≤ 2 + C ^ 2))).mul
    (by norm_num : (0:ℝ) ≤ 2)
  convert h using 1
  funext ω
  unfold Axial.energy Axial.square
  ring

/-- Main estimate for one unhit axial bilinear. A genuinely raw,
separate exterior coefficient is allowed as the scalar u. -/
theorem untouched {s : Ω → Axial ι} {u t : Ω → ℝ} {v C S J : ℝ}
    (ha : 0 < a) (hZ : 0 < Z)
    (hn : ∀ ω, 0 ≤ t ω) (haB : ∀ ω, 0 ≤ (s ω).square)
    (hsq : ∀ ω, t ω ≤ Real.sqrt ((s ω).p * (s ω).square) + C * (s ω).diagonal)
    (hs : Budget μ Z (fun ω => a ^ 2 * (s ω).signed) S)
    (hj : Budget μ Z (fun ω => a ^ 2 * (s ω).joint) J)
    (hu : Budget μ Z (fun ω => u ω ^ 2 * (s ω).p) (a ^ 4 * v))
    (hm : AEStronglyMeasurable (fun ω => |u ω * t ω|) μ) :
    (∫ ω, |u ω * t ω| ∂μ) / Z ≤ a * ((v + 2 * (S + (2 + C ^ 2) * J)) / 2) ∧
    Integrable (fun ω => |u ω * t ω|) μ := by
  apply transfer ha hZ (fun ω => (s ω).hp) _ _ hu (axial_energy hs hj) hm
  · intro ω
    exact mul_nonneg (by norm_num) (add_nonneg (haB ω)
      (mul_nonneg (sq_nonneg C) (s ω).joint_nonneg))
  · exact fun ω => (s ω).weighted_square (hn ω) (haB ω) (hsq ω)

end XuGap.Sprint30

#print axioms XuGap.Sprint30.Budget.add
#print axioms XuGap.Sprint30.Budget.mul
#print axioms XuGap.Sprint30.Budget.majorize
#print axioms XuGap.Sprint30.Budget.unscale
#print axioms XuGap.Sprint30.weighted_young
#print axioms XuGap.Sprint30.transfer
#print axioms XuGap.Sprint30.axial_energy
#print axioms XuGap.Sprint30.untouched
