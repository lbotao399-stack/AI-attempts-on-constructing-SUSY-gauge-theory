import ChargeLimit.GDMixed

/-! Jacobi's formula near the identity gives the contact term and the oriented two-hop trace in a finite matrix. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Annulus (axis)
variable {I : Type} [Fintype I] [DecidableEq I] {A B C D F : Mat I I}
  {x y a b : ℝ} {f g : ℝ → ℝ → ℝ}

def line (D A : Mat I I) (x : ℝ) := D + x • A

def pencil (D A B C : Mat I I) (x y : ℝ) :=
  line (line D A x) (line B C x) y

def energy (D A B C : Mat I I) (x y : ℝ) := Real.log ‖(pencil D A B C x y).det‖

omit [Fintype I] [DecidableEq I] in
@[simp] lemma zero (D A : Mat I I) : line D A 0 = D := by simp [line]

lemma speed (D A : Mat I I) : HasDerivAt (line D A) A 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const A).const_add D)

lemma inner_log (h : D.det ∈ Complex.slitPlane) (A : Mat I I) :
    HasDerivAt (fun y => Real.log ‖(line D A y).det‖) (D⁻¹ * A).trace.re 0 := by
  have hh := Screening.log_deriv (speed D A) (by simpa using h)
  rw [zero] at hh
  simp_rw [← Complex.log_re]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hh

lemma outer_log (A B C : Mat I I) :
    HasDerivAt (fun x => ((line 1 A x)⁻¹ * line B C x).trace.re)
      ((C - A * B).trace.re) 0 := by
  have hu := Screening.inv_deriv (speed 1 A) (by simp)
  have hh := Screening.tr_deriv (hu.fun_mul (speed B C))
  simp [neg_add_eq_sub] at hh
  rw [← Matrix.trace_sub] at hh
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hh

theorem normalized (A B C : Mat I I) :
    Mixed (energy 1 A B C) (C - A * B).trace.re := by
  have hi : ∀ᶠ x in 𝓝 0, (line 1 A x).det ∈ Complex.slitPlane :=
    (Screening.det_deriv (speed 1 A)).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.one_mem_slitPlane]))
  refine ⟨?_,(outer_log A B C).congr_of_eventuallyEq ?_⟩
  · filter_upwards [hi] with x hx using (inner_log hx (line B C x)).differentiableAt
  filter_upwards [hi] with x hx using (inner_log hx (line B C x)).deriv

end ChargeLimit.VectorLoop.FiniteDet
