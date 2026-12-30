import LapDivide

/-!
# Geometric decay from finitely many common interior nodes
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric
namespace LocalHankel
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable [CompleteSpace H] {R : ℝ}

theorem zeros (p : 0 < R) (D : Finset ℂ)
    {M : ℝ} (q : 0 ≤ M) {f : ℂ → H} (d : Differentiable ℂ f)
    (b : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ M)
    (a : ∀ u ∈ D, ‖u‖ ≤ R/8 ∧ f u = 0)
    {z : ℂ} (e : ‖z‖ ≤ R/4) : ‖f z‖ ≤ M * (1/2)^D.card := by
  induction D using Finset.induction_on generalizing f M with
  | empty =>
    simpa using b z (by linarith)
  | @insert u D hd ih =>
    obtain ⟨w,h⟩ := a u (Finset.mem_insert_self _ _)
    obtain ⟨d',b'⟩ := divide p q d b w h
    have k (x) (j : x ∈ D) : ‖x‖ ≤ R/8 ∧ dslope f u x = 0 := by
      obtain ⟨t,m⟩ := a x (Finset.mem_insert_of_mem j)
      have ne : x ≠ u := by rintro rfl;exact hd j
      refine ⟨t,?_⟩
      rw [dslope_of_ne _ ne,slope_def_module,m,h,sub_zero,smul_zero]
    have l := ih (by positivity) d' b' k
    have t : ‖z-u‖ ≤ 3*R/8 := by linarith [norm_sub_le z u]
    rw [Finset.card_insert_of_not_mem hd,pow_succ]
    calc
      ‖f z‖ = ‖(z-u) • dslope f u z‖ := by rw [sub_smul_dslope,h,sub_zero]
      _ ≤ 3*R/8 * (M / (3*R/4) * (1/2)^D.card) := by
        rw [norm_smul]
        exact mul_le_mul t l (norm_nonneg _) (by positivity)
      _ = _ := by field_simp;ring

#print axioms LocalHankel.zeros
end LocalHankel
