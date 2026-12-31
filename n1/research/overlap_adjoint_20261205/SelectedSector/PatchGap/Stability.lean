import PatchGap.Row

/-! The fixed-patch coefficient estimate follows from the differentiated operator at zero. The path-value perturbation and the perturbation of the marked path are charged separately. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open Filter Topology
open scoped ContDiff
open ActualU1GaugeAdmissionU01
variable {S : Type} [Fintype S]
variable {T I : Type} [Fintype T] [Fintype I]
variable (b : Bond S T I)

theorem perturbation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → E →L[ℝ] ℝ) (h : regularRow L 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ p in 𝓝 (0:E), ∀ d u : E,
      |L p d - L 0 u| ≤ D * (‖p‖ * ‖d‖ + ‖d-u‖) := by
  obtain ⟨C,hc,a⟩ := (h.differentiableAt (by simp)).isBigO_sub.exists_nonneg
  refine ⟨max C ‖L 0‖,hc.trans (le_max_left _ _),?_⟩
  filter_upwards [a.bound] with p hp d u
  rw [sub_zero] at hp
  rw [← Real.norm_eq_abs,show L p d-L 0 u = (L p-L 0) d + L 0 (d-u) by
    rw [sub_apply,map_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [mul_add,← mul_assoc]
  exact add_le_add (((L p-L 0).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (hp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) (norm_nonneg _)))
    (((L 0).le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

theorem Bond.stable :
    ∃ D : Fin 3 → ℝ, (∀ c, 0 ≤ D c) ∧ ∀ᶠ p in 𝓝 (0 : Input S T I), ∀ c d u,
      |b.read p d c - b.read 0 u c| ≤ D c * (‖p‖ * ‖d‖ + ‖d-u‖) := by
  choose D nn cap using fun c => perturbation (E := Input S T I) (b.row c) (b.row_zero c)
  refine ⟨D,nn,eventually_all.mpr fun c => ?_⟩
  filter_upwards [cap c] with p hp d u
  rw [← row_apply,← row_apply]
  exact hp d u

theorem Bond.physical_deriv {f : ℝ → Input S T I} {v : Input S T I}
    (a : HasDerivAt f v 0) (h : 0 < squared (b.mean (f 0))) :
    ∃ Y : Mat2, HasDerivAt (fun t => normalize (b.mean (f t))) Y 0 ∧
      ∀ c, coord c (Y * star (normalize (b.mean (f 0)))) = b.read (f 0) v c :=
  normalized_deriv ((b.smooth_mean.differentiable (by simp) (f 0)).hasFDerivAt.comp_hasDerivAt _ a) h

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.perturbation
#print axioms XuGap.PatchGap.Bond.stable
#print axioms XuGap.PatchGap.Bond.physical_deriv
