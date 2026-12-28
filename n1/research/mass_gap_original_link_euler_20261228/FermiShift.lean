import XuGap.SusyVariation

/-!
# The odd shift, with the action insertion on the left

Write a nonempty word as a first row u followed by the rows B.
To contract a later row, place u in its vacated slot, with a minus
sign. Moving u to the front then gives exactly the alternating
Grassmann deletion sign. This also fixes the ordering at collisions.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

open ActualMicroscopicRowsU01
variable (r : ActualU1FiniteRegulator) (ξ : Site r.geometry.n → Fin 4 → ℂ)
    {k : ℕ} (b : r.gaugeConfig → ℂ)
    (u : r.gaugeConfig → r.slots → ℂ)
    (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ)

def susyShiftContact (V : r.gaugeConfig) : ℂ :=
  b V * (originalProduct r V (B V) * (u V ⬝ᵥ susyShift r ξ V) -
    ∑ j, (B V *ᵥ susyShift r ξ V) j * originalProduct r V ((B V).updateRow j (u V)))

def susyShiftExponent (V : r.gaugeConfig) : ℂ :=
  b V * originalProduct r V
    (appendedRows (B V) (susyShift r ξ V ᵥ* actualU1Form r V) (u V))

theorem shift_pointwise_zero (V : r.gaugeConfig) :
    susyShiftContact r ξ b u B V + susyShiftExponent r ξ b u B V = 0 := by
  by_cases h : originalActive r V
  · let o := slotOrder r.geometry.n
    let A := actualU1Form r V
    have hn := slotCount_pos r.geometry.n
    have he := slotWord_shear o hn A (actualU1Form_skew r V h) (B V) (u V) (susyShift r ξ V)
    have hf := slotWord_flip o hn A (B V) (u V) (susyShift r ξ V ᵥ* A)
    rw [he] at hf
    simp only [susyShiftContact,susyShiftExponent,originalProduct,fieldWord_slot]
    unfold A o at hf
    simp only [actualU1Form] at hf ⊢
    rw [hf,mul_neg,mul_neg,← sub_eq_add_neg,sub_eq_zero]
    congr 1
    rw [mul_sub,mul_assoc,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  unfold originalActive at h
  simp [susyShiftContact,susyShiftExponent,originalProduct,not_ne_iff.mp h]

variable {r b u B} {l : Link r.geometry.n} {a : Fin 3}

theorem shift_exponent_continuous (h : LinkC1 l a b) (hu : LinkRow r l a u)
    (hb : LinkRows r l a B) : Continuous (susyShiftExponent r ξ b u B) := by
  have hh := hb.append (susyEquation_row r ξ l a) hu
  have hw := (linkWeight_continuous_mul l a r.beta
    (fun _ hv => linkValue_continuous (h.mul hh.word) hv)).1
  exact hw.congr (fun V => linkReading_original _ _ _ V)

theorem shift_contact_continuous (h : LinkC1 l a b) (hu : LinkRow r l a u)
    (hb : LinkRows r l a B) : Continuous (susyShiftContact r ξ b u B) :=
  (shift_exponent_continuous ξ h hu hb).neg.congr fun V =>
    (eq_neg_of_add_eq_zero_left (shift_pointwise_zero r ξ b u B V)).symm

end XuGap

#print axioms XuGap.shift_pointwise_zero
#print axioms XuGap.shift_exponent_continuous
#print axioms XuGap.shift_contact_continuous
