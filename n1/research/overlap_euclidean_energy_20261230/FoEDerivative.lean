import FoEDense
import GoT.Lib.Energy
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Cauchy–Riemann for Euclidean matrix coefficients on the open half-line
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex
namespace EuclideanEnergy
variable {T : Theory}

variable {B : ℝ → T.H →L[ℂ] T.H}

theorem line (v : T.U.smooth) (x : E4) :
    HasDerivAt (fun s : ℝ => T.U.trans (s • x) v) (T.U.gen x v : T.H) 0 := by
  have e : HasDerivAt (fun s : ℝ => s • x) x 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
  have d := Energy.gen_hasFDerivAt T.U v
  rw [show (0 : E4) = (0 : ℝ) • x by simp] at d
  simpa only [zero_smul,Function.comp_def] using d.comp_hasDerivAt (0 : ℝ) e

theorem horizontal (b : Continuation T B) (w : T.H) (v : T.U.smooth) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Kernel T B w v) ⟪w,B t (T.U.gen axis v)⟫_ℂ (↑t * I) := by
  have a := (interior b w v).differentiableAt (x := ↑t * I)
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by simpa))
  have p := a.hasDerivAt
  have k := p
  rw [show (↑t * I : ℂ) = ↑(0 : ℝ) + ↑t * I by simp] at k
  have r := (k.comp (↑(0 : ℝ)) ((hasDerivAt_id _).add_const (↑t * I))).comp_ofReal
  have y := ((B t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (line (T := T) v axis)
  have u := (hasDerivAt_const (0 : ℝ) w).inner ℂ y
  have h : HasDerivAt (fun s : ℝ => ⟪w,B t (T.U.trans (s • axis) v)⟫_ℂ)
      (deriv (Kernel T B w v) (↑t * I)) 0 := by
    simpa [Function.comp_def, Kernel] using r
  have e : deriv (Kernel T B w v) (↑t * I) = ⟪w,B t (T.U.gen axis v)⟫_ℂ := by
    simpa using h.unique u
  rwa [← e]

theorem vertical (b : Continuation T B) (w : T.H) (v : T.U.smooth) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y : ℝ => ⟪w,B y v⟫_ℂ) (I * ⟪w,B t (T.U.gen axis v)⟫_ℂ) t := by
  have d := horizontal b w v ht
  have p := (d.comp (↑t : ℂ) ((hasDerivAt_id (↑t : ℂ)).mul_const I)).comp_ofReal
  simpa [Kernel,Function.comp_def,Move.trans_zero,mul_comm] using p

#print axioms EuclideanEnergy.line
#print axioms EuclideanEnergy.horizontal
#print axioms EuclideanEnergy.vertical
end EuclideanEnergy
