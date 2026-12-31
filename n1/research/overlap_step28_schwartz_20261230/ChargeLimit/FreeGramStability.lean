import ChargeLimit.FreeGramIsometry
import ChargeLimit.FreeGramGrowth

/-! A fixed entrywise window gives a simultaneous lower estimate for every spin row, without assuming finite-cutoff reflection positivity. -/
noncomputable section
open Paper Matrix Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.FreeGram
open Cube Tubes Ordered Physical Coordinates

variable {F : Flow} {g : Test} {α : Fin 4} {δ ε κ C K : ℝ}
variable {x : Stage} {D : Data} {s : ℝ} {z : ℂ}

def Within (A : Table) (g : Test) (z : ℂ) :=
  ∀ a b, ‖z * A a b - bare g a b‖ ≤ 1/48

variable {A : Table}

theorem Within.error (h : Within A g z) (hg : Near g (1/48)) (a b : Cube.Input) :
    ‖adj (z • A) a b - diag a b‖ ≤ 1/24 := by
  have he := adj_error (z • A) (bare g) a b
  rw [recover hg.toProbe,Matrix.smul_apply,smul_eq_mul] at he
  refine (norm_sub_le_norm_sub_add_norm_sub _ (smear g a b) _).trans ?_
  rw [he]
  linarith [h (reflected a) b,estimate hg a b]

theorem Within.unit (h : Within A g z) (hg : Near g (1/48)) : IsUnit (z • A) :=
  recover_unit (nonsingular (h.error hg))

theorem Within.lower (h : Within A g z) (hg : Near g (1/48)) (v : Spin) :
    24 * Minor.energy v ≤ (z * test A v v).re := by
  rw [← test_scale,← adj_form,← vector_energy]
  exact FreeGram.lower (h.error hg) _

theorem Within.component (h : Within A g z) (hg : Near g (1/48)) (α : Fin 4) :
    24 ≤ ‖z‖ * ‖test A (unitSpin α) (unitSpin α)‖ := by
  rw [← norm_mul]
  simpa only [unit_energy,mul_one] using
    (h.lower hg (unitSpin α)).trans (Complex.re_le_norm _)

theorem simultaneous {f : Test} (hg : Near g (1/48))
    (h : ∀ᶠ x in nested, Within (F.measured f x) g z) (α : Fin 4) :
    Signal F f α := by
  have hz : 0 < ‖z‖ := by
    obtain ⟨x,hx⟩ := h.exists
    by_contra! hn
    exact (show (0:ℝ) < 24 by norm_num).not_ge ((hx.component hg α).trans
      (mul_nonpos_of_nonpos_of_nonneg hn (norm_nonneg _)))
  exact ⟨24 / ‖z‖,by positivity,h.mono fun x hx =>
    (div_le_iff₀' hz).mpr (hx.component hg α)⟩

end ChargeLimit.FreeGram
