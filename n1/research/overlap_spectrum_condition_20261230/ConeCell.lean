import ConeDistance
import ConeCut

/-!
# Every nonzero small spectral cell yields a smooth unit vector with close mean momentum
-/
noncomputable section
open scoped ComplexOrder ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace SUSYCone
variable {T : Theory}

open Band PoincareRep Set

theorem find_state (T : Theory) (f : Test) (v : T.H) (nz : smear T.U (ofSym f) v ≠ 0) :
    ∃ w : T.U.smooth, ‖(w : T.H)‖ = 1 ∧
      ∀ χ, (∀ q, symbol χ q * f q = f q) → (w : T.H) = smear T.U χ (w : T.H) := by
  let z := smear T.U (ofSym f) v
  have p : 0 < ‖z‖ := norm_pos_iff.mpr nz
  let a := (‖z‖⁻¹ : ℝ)
  have ha : 0 ≤ a := (inv_pos.mpr p).le
  have m : (a : ℂ) • z ∈ T.U.smooth :=
    T.U.smooth.smul_mem _ (smear_mem_smooth T.U _ v)
  refine ⟨⟨_,m⟩,?_,fun χ e => ?_⟩
  · change ‖(a : ℂ) • z‖ = 1
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    exact inv_mul_cancel₀ p.ne'
  · change (a : ℂ) • z = smear T.U χ ((a : ℂ) • z)
    rw [map_smul,show smear T.U χ z = z from acts T e v]

theorem small_cell (T : Theory) (f : Test) (cf : HasCompactSupport f) {p : E4} {r : ℝ}
    (hr : 0 < r) (s : tsupport f ⊆ Metric.ball p r) (v : T.H)
    (nz : smear T.U (ofSym f) v ≠ 0) :
    ∃ w : T.U.smooth, ‖(w : T.H)‖ = 1 ∧ dist (mean T w) p < 3 * r := by
  obtain ⟨w,u,h⟩ := find_state T f v nz
  obtain ⟨χ,e,b⟩ := cutoff cf hr s
  refine ⟨w,u,?_⟩
  rw [dist_eq_norm]
  apply four_bound _ hr
  apply coordinate_error _ w u
  intro μ
  have j := sup_bound T _ r (b μ) (w : T.H)
  rw [smear_sub,smear_smul,← P_smear T.U μ χ _ w (h χ e),← h χ e,u,mul_one] at j
  exact j

#print axioms SUSYCone.find_state
#print axioms SUSYCone.small_cell
end SUSYCone
