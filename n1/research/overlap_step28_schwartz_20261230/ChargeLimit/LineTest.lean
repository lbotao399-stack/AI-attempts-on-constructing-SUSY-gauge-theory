import ChargeLimit.LineIntegral

/-! Rapid decay of the line integral, with explicit integrable
majorants for every weighted derivative. -/
noncomputable section
open MeasureTheory Filter
namespace ChargeLimit.Spectrum

variable (v : X) (k : Test) {g : ℝ → ℂ}

def majorant (g : ℝ → ℂ) (m n : ℕ) (t : ℝ) : ℝ :=
  2 ^ (m-1) * (‖g t‖ * jet m n k + (‖t‖^m * ‖g t‖) * (‖v‖^m * jet 0 n k))

lemma majorant_int (hg : Envelope g) (m n : ℕ) :
    Integrable (majorant v k g m n) :=
  ((hg.int.norm.mul_const _).add ((hg.moments m).mul_const _)).const_mul _

lemma majorize (g : ℝ → ℂ) (m n : ℕ) (t : ℝ) (x : X) :
    ‖x‖ ^ m * ‖iteratedFDeriv ℝ n (family v k g t) x‖ ≤ majorant v k g m n t := by
  rw [family_deriv,norm_smul]
  let y := x - t • v
  let A := ‖iteratedFDeriv ℝ n k y‖
  have hx : ‖x‖ ≤ ‖y‖ + ‖t‖*‖v‖ := by
    have he : x = y + t • v := (sub_add_cancel _ _).symm
    calc
      _ = ‖y + t • v‖ := congrArg norm he
      _ ≤ _ := by rw [← norm_smul]; exact norm_add_le _ _
  have hA : A ≤ jet 0 n k := k.norm_iteratedFDeriv_le_seminorm ℂ n y
  have hB : ‖y‖^m * A ≤ jet m n k := k.le_seminorm ℂ m n y
  calc
    _ ≤ (2:ℝ) ^ (m-1) * (‖y‖^m + (‖t‖*‖v‖)^m) * (‖g t‖*A) := by
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hx _).trans
        (add_pow_le (norm_nonneg _) (by positivity) _)) (by positivity)
    _ = (2:ℝ) ^ (m-1) * (‖g t‖ * (‖y‖^m * A) + (‖t‖^m * ‖g t‖) * (‖v‖^m * A)) := by
      rw [mul_pow]; ring
    _ ≤ _ := by
      unfold majorant
      gcongr

lemma family_integrable (hg : Envelope g) : IntegrableTests (family v k g) volume :=
  ⟨family_meas v k hg,fun m n => ⟨_,majorant_int v k hg m n,majorize v k g m n⟩⟩

def lineTest (hg : Envelope g) : Test := (family_integrable v k hg).integral

lemma lineTest_apply (hg : Envelope g) (x : X) :
    lineTest v k hg x = ∫ t, g t * k (x - t • v) := rfl

end ChargeLimit.Spectrum
