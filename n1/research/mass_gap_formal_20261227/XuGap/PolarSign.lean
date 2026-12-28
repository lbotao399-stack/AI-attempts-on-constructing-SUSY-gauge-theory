import XuGap.WilsonEnergy

/-!
# A continuous scalar extension of the sign

The extension agrees with sign on the entire admitted spectrum.
Outside it the extension can be used to define continuous integrands,
which will be multiplied by a vanishing gauge weight.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace XuGap

def plateauSign (t : ℝ) := t / max |t| (1/2)

theorem plateauSign_continuous : Continuous plateauSign :=
  continuous_id.div (continuous_id.abs.max continuous_const)
    (fun _ => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)).ne')

theorem plateauSign_formula {t : ℝ} (h : 1/2 ≤ t^2) : plateauSign t = t / |t| := by
  have ht : 1/2 ≤ |t| := by nlinarith [sq_abs t, abs_nonneg t]
  rw [plateauSign, max_eq_left ht]

theorem plateauSign_unit {t : ℝ} (h : 1/2 ≤ t^2) : plateauSign t * plateauSign t = 1 := by
  rw [plateauSign_formula h, div_mul_div_comm, ← sq, ← sq, sq_abs, div_self (by linarith)]

theorem plateauSign_times_abs {t : ℝ} (h : 1/2 ≤ t^2) : plateauSign t * |t| = t := by
  rw [plateauSign_formula h, div_mul_cancel₀]
  exact abs_ne_zero.mpr (by intro ht; rw [ht] at h; norm_num at h)

variable {S : Type*} [Fintype S] [DecidableEq S] {A : CBlock S}

def polarSign (A : CBlock S) := cfc plateauSign A

theorem polarSign_star (A : CBlock S) : star (polarSign A) = polarSign A :=
  IsSelfAdjoint.cfc

theorem polarSign_square (hA : IsSelfAdjoint A)
    (h : ∀ {r : ℝ}, r ∈ spectrum ℝ A → 1 / 2 ≤ r ^ 2) :
    polarSign A * polarSign A = 1 := by
  unfold polarSign
  rw [← cfc_mul _ _ _ plateauSign_continuous.continuousOn plateauSign_continuous.continuousOn]
  exact (cfc_congr (g := fun _ => 1) (fun _ hr => plateauSign_unit (h hr))).trans
    (cfc_const_one ℝ A hA)

theorem polarSign_unitary (hA : IsSelfAdjoint A)
    (h : ∀ {r : ℝ}, r ∈ spectrum ℝ A → 1 / 2 ≤ r ^ 2) :
    polarSign A ∈ unitary _ := by
  rw [unitary.mem_iff, polarSign_star, polarSign_square hA h]
  exact ⟨rfl, rfl⟩

theorem polarSign_factor (hA : IsSelfAdjoint A)
    (h : ∀ {r : ℝ}, r ∈ spectrum ℝ A → 1 / 2 ≤ r ^ 2) :
    polarSign A * cfc (abs : ℝ → ℝ) A = A := by
  rw [polarSign, ← cfc_mul _ _ _ plateauSign_continuous.continuousOn continuous_abs.continuousOn]
  exact (cfc_congr (g := id) (fun _ hr => plateauSign_times_abs (h hr))).trans
    (cfc_id ℝ A hA)

/-- At the free point the modulus dominates the identity. Factor
the excess as the square of a continuous function of the kernel. -/
theorem absolute_square_excess
    (hA : IsSelfAdjoint A) (h : ∀ {r : ℝ}, r ∈ spectrum ℝ A → 1 ≤ r ^ 2) :
    ∃ B : CBlock S, cfc (abs : ℝ → ℝ) A = 1 + star B * B := by
  let f : ℝ → ℝ := fun t => Real.sqrt (|t| - 1)
  have hf : Continuous f := (continuous_abs.sub continuous_const).sqrt
  refine ⟨cfc f A, ?_⟩
  have hb : IsSelfAdjoint (cfc f A) := IsSelfAdjoint.cfc
  rw [hb.star_eq, ← cfc_mul _ _ A hf.continuousOn hf.continuousOn,
    ← cfc_const_one ℝ A hA,
    ← cfc_add A (fun _ => (1 : ℝ)) (fun t => f t * f t) continuousOn_const
      (hf.mul hf).continuousOn]
  apply cfc_congr
  intro r hr
  have hr' : 0 ≤ |r| - 1 := by nlinarith [h hr, sq_abs r, abs_nonneg r]
  change |r| = 1 + Real.sqrt (|r| - 1) * Real.sqrt (|r| - 1)
  rw [Real.mul_self_sqrt hr']
  ring

theorem absolute_realForm_lower
    (hA : IsSelfAdjoint A) (h : ∀ {r : ℝ}, r ∈ spectrum ℝ A → 1 ≤ r ^ 2)
    (v : SpinSpace S) : ‖v‖ ^ 2 ≤ realForm v (cfc (abs : ℝ → ℝ) A) := by
  obtain ⟨B,hB⟩ := absolute_square_excess hA h
  rw [hB, realForm_add, realForm_one, realForm_square]
  exact le_add_of_nonneg_right (sq_nonneg _)

end XuGap

#print axioms XuGap.plateauSign_continuous
#print axioms XuGap.plateauSign_formula
#print axioms XuGap.plateauSign_unit
#print axioms XuGap.plateauSign_times_abs
#print axioms XuGap.polarSign_star
#print axioms XuGap.polarSign_square
#print axioms XuGap.polarSign_unitary
#print axioms XuGap.polarSign_factor
#print axioms XuGap.absolute_square_excess
#print axioms XuGap.absolute_realForm_lower
