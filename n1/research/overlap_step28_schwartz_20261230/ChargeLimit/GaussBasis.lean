import ChargeLimit.FluctSigned

/-! Use the actual free-link/color axes for the Hessian determinant. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Asymptotic

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

namespace Gaussian
open Module LinearMap.BilinForm
open LocalHaar (Space)

abbrev Axis (E : Type) := E × Fin 3

def basis (E : Type) [Fintype E] : Basis (Axis E) ℝ (Space E) :=
  (Pi.basisFun ℝ (E × Fin 3)).map (LinearEquiv.curry ℝ ℝ E (Fin 3))

lemma component (u : Space E) (i : Axis E) : (basis E).repr u i = u i.1 i.2 := by
  rw [basis,Basis.map_repr]
  simp [Pi.basisFun_repr,Function.uncurry]

def bilinear (A : Links E → ℝ) := (hessian (Asymptotic.cost A) 0).toBilinForm

def matrix (A : Links E → ℝ) := toMatrix (basis E) (bilinear A)

def determinant (A : Links E → ℝ) := (matrix A).det

lemma entries (A : Links E → ℝ) (i j : Axis E) :
    matrix A i j = hessian (Asymptotic.cost A) 0 (basis E i) (basis E j) := by
  rw [matrix,toMatrix_apply]
  rfl

lemma positive (P : Phase A) {u : Space E} (hu : u ≠ 0) : 0 < bilinear A u u := by
  obtain ⟨D⟩ := window E
  have hs : 0 < size u := by
    obtain ⟨e,he⟩ := Function.ne_iff.mp hu
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
    exact ⟨e,Finset.mem_univ _,Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩⟩
  change 0 < form A u
  linarith only [(mul_pos (D.rate_pos P) hs).trans_le (D.quadratic_le P u)]

lemma symmetric (P : Phase A) : LinearMap.IsSymm (bilinear A) :=
  LinearMap.IsSymm.mk fun u v => P.smooth.isSymmSndFDerivAt (by simp) u v

end Gaussian

end ChargeLimit.Asymptotic
