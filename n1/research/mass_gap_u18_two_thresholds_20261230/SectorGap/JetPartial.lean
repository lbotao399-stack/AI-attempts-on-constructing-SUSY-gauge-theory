import LatticeDag.Symmetry
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Differentiating the classical color triplet

The derivative is with respect to the real spacetime coordinate.
The color cross product is real bilinear even on complex triplets.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry
open scoped ContDiff
namespace SectorGap.LocalOrder.Jets

abbrev Vector := Fin 3 → ℂ
abbrev Field := R4 → Vector

def bilinear : Vector →L[ℝ] Vector →L[ℝ] Vector :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => ((crossL v).restrictScalars ℝ).toContinuousLinearMap
    map_add' := by
      intro v w
      apply ContinuousLinearMap.ext
      intro u
      change cross (v+w) u = cross v u + cross w u
      funext i
      fin_cases i <;> simp [cross] <;> ring
    map_smul' := by
      intro t v
      apply ContinuousLinearMap.ext
      intro u
      change cross (t • v) u = t • cross v u
      simpa only [Complex.coe_smul] using cross_smul_left (t : ℂ) v u }

variable {v w : Field}

theorem partial_sum (μ : Fin 4) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    partialD μ (fun x => v x + w x) = fun x => partialD μ v x + partialD μ w x := by
  funext x
  unfold partialD
  rw [fderiv_add (hv.differentiable (by norm_num) x) (hw.differentiable (by norm_num) x)]
  rfl

theorem partial_cross (μ : Fin 4) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    partialD μ (fun x => cross (v x) (w x)) = fun x =>
      cross (v x) (partialD μ w x) + cross (partialD μ v x) (w x) := by
  funext x
  change fderiv ℝ (fun y => bilinear (v y) (w y)) x (Pi.single μ 1) = _
  rw [bilinear.fderiv_of_bilinear (hv.differentiable (by norm_num) x)
      (hw.differentiable (by norm_num) x)]
  rfl

theorem partial_twice (μ ν : Fin 4) (hv : ContDiff ℝ ∞ v) (x : R4) :
    partialD μ (partialD ν v) x =
      fderiv ℝ (fderiv ℝ v) x (Pi.single μ 1) (Pi.single ν 1) := by
  have d : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := ∞) (by norm_num)).differentiable (by norm_num) x
  change fderiv ℝ (fun y => fderiv ℝ v y (Pi.single ν 1)) x (Pi.single μ 1) = _
  rw [fderiv_clm_apply d (differentiableAt_const (Pi.single ν (1 : ℝ) : R4))]
  simp

theorem partial_swap (μ ν : Fin 4) (hv : ContDiff ℝ ∞ v) :
    partialD μ (partialD ν v) = partialD ν (partialD μ v) := by
  funext x
  rw [partial_twice _ _ hv,partial_twice _ _ hv]
  exact (hv.contDiffAt (x := x)).isSymmSndFDerivAt (by
    simp
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)) _ _

theorem jacobi (u v w : Vector) :
    cross u (cross v w) = cross (cross u v) w + cross v (cross u w) := by
  funext i
  fin_cases i <;> simp [cross] <;> ring

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.partial_cross
#print axioms SectorGap.LocalOrder.Jets.partial_swap
#print axioms SectorGap.LocalOrder.Jets.jacobi
