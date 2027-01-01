import ExactContacts.FibreMap

/-!
# Lift a path and its algebraic transpose separately
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01 XuGap.MagneticGrid
variable {n : ℕ} {U V : Config n} {z : ℂ} {δ r : ℝ}

def entry (b : Bool) (A : Mat3) : Mat3 := if b then Aᵀ else A

def rotate (b : Bool) (U : Config n) (μ : Fin 4) (z : ℂ) :=
  assemble n fun x => entry b (colour (U (x,μ)) z)

theorem rotate_zero (b : Bool) (U : Config n) (μ : Fin 4) : rotate b U μ 0 = 1 := by
  cases b <;> simp only [rotate,entry,colour_zero,Bool.false_eq_true,if_false,if_true,
    Matrix.transpose_one,assemble_one]

theorem rotate_star (a : ∀ l, 0 < scale (U l) t) (μ : Fin 4) :
    rotate true U μ t = star (rotate false U μ t) := by
  rw [rotate,rotate,assemble_star]
  apply congrArg (assemble n)
  funext x
  exact (colour_transpose (a (x,μ))).trans (congrArg star (colour_real (a (x,μ))).symm)

theorem entry_linear (b : Bool) : ∃ L : Mat3 →L[ℂ] Mat3, ∀ M, L M = entry b M := by
  cases b
  · exact ⟨ContinuousLinearMap.id _ _,fun _ => rfl⟩
  exact ⟨(Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℂ ℂ).toContinuousLinearEquiv
    |>.toContinuousLinearMap,fun _ => rfl⟩

theorem rotate_analytic (b : Bool) (μ : Fin 4) (h : ∀ l, denom (U l) z ≠ 0) :
    DifferentiableAt ℂ (rotate b U μ) z := by
  obtain ⟨L,p⟩ := entry_linear b
  unfold rotate
  apply (assemble n).differentiableAt.comp z (f:=fun w x => entry b (colour (U (x,μ)) w))
  rw [differentiableAt_pi]
  intro x
  simp only [←p]
  exact L.differentiableAt.comp z (colour_diff (h (x,μ)))

theorem rotate_continuous (b : Bool) (μ : Fin 4) (h : ∀ l, denom (U l) z ≠ 0) :
    ContinuousAt (fun A => rotate b A μ z) U := by
  obtain ⟨L,p⟩ := entry_linear b
  unfold rotate
  refine (assemble n).continuous.continuousAt.comp (x:=U)
    (f:=fun (A : Config n) (x : Site n) => entry b (colour (A (x,μ)) z)) ?_
  rw [continuousAt_pi]
  intro x
  simp only [←p]
  have e : ContinuousAt (fun A : Config n => (A (x,μ),z)) U :=
    ((continuous_apply _).prodMk continuous_const).continuousAt
  have a : ContinuousAt (fun A : Config n => colour (A (x,μ)) z) U :=
    (colour_continuous (p:=(U (x,μ),z)) (h _)).comp (f:=fun A : Config n => (A (x,μ),z)) e
  exact L.continuous.continuousAt.comp a

end ExactContacts.Radial
