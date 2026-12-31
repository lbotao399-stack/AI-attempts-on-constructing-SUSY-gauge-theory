import Mathlib
import MassGapBootstrap

/-!
# Energy compression and the last translation Ward identity

All operators used here are bounded compressions or maps with a
bounded-energy input. No norm of an uncompressed field is assumed.
-/

noncomputable section

open MeasureTheory Filter Topology Set

open scoped InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The largest compressed component norm at a given energy. -/
def magnitude (D : ι → ℝ → H →L[ℂ] H) (E : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => ‖D i E‖)

theorem le_magnitude (D : ι → ℝ → H →L[ℂ] H) (E : ℝ) (i : ι) :
    ‖D i E‖ ≤ magnitude D E :=
  Finset.le_sup' (fun i => ‖D i E‖) (Finset.mem_univ i)

theorem magnitude_nonneg (D : ι → ℝ → H →L[ℂ] H) (E : ℝ) :
    0 ≤ magnitude D E := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (norm_nonneg _).trans (le_magnitude D E i)

theorem magnitude_zero (D : ι → ℝ → H →L[ℂ] H) (E : ℝ)
    (h : magnitude D E = 0) : ∀ i, D i E = 0 := by
  intro i
  exact norm_eq_zero.mp (le_antisymm ((le_magnitude D E i).trans h.le) (norm_nonneg _))

theorem compress_contracts (P A : H →L[ℂ] H) (hp : ‖P‖ ≤ 1) :
    ‖P.comp (A.comp P)‖ ≤ ‖A‖ := by
  have ha : ‖A.comp P‖ ≤ ‖A‖ := calc
    _ ≤ ‖A‖ * ‖P‖ := A.opNorm_comp_le P
    _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = _ := mul_one _
  calc
    _ ≤ ‖P‖ * ‖A.comp P‖ := P.opNorm_comp_le _
    _ ≤ 1 * ‖A‖ := mul_le_mul hp ha (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem magnitude_mono (D : ι → ℝ → H →L[ℂ] H) (P : ℝ → H →L[ℂ] H)
    (hnorm : ∀ x, 0 < x → ‖P x‖ ≤ 1)
    (restrict : ∀ i x y, 0 < x → x ≤ y → D i x = (P x).comp ((D i y).comp (P x)))
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    magnitude D x ≤ magnitude D y := by
  refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr ?_
  intro i _
  rw [restrict i x y hx hxy]
  exact (compress_contracts (P x) (D i y) (hnorm x hx)).trans (le_magnitude D y i)

/-- The vacuum sector conclusion of Xu (1.3). -/
theorem vacuum_range (Ω : H) (P HP : H →L[ℂ] H) (fixes : P Ω = Ω)
    (unique : ∀ v, HP v = 0 → P v ∈ Submodule.span ℂ ({Ω} : Set H))
    (vanish : HP = 0) :
    LinearMap.range P.toLinearMap = Submodule.span ℂ ({Ω} : Set H) := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact unique v (by simp [vanish])
  · exact (Submodule.span_singleton_le_iff_mem Ω _).mpr ⟨Ω, fixes⟩

end XuGap
