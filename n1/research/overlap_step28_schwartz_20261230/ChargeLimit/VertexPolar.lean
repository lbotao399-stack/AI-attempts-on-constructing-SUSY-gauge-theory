import ChargeLimit.VertexEnergy

/-! A polarization estimate in unweighted coarse mass. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FreeHessian

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Chart (Field Index Near mask unit hessian action diag line block massRow farRow far)
open Asymptotic.Gaussian (Axis basis matrix determinant)
open Fluctuation (energy center)
open LocalHaar (put)

variable {i j : I N} (L : Bounds c)

open Chart (Box sq link field slot)
open Force (Face faces visits)
open scoped ContDiff
variable {X Y Z : Chart.Field N} {p : Face N} {u v : U N} {t : ℝ}

open LogDet (speed)
variable {M : ℝ}

open Chart.Bounds.Modulus (budget budget_pos opt_bound kinetic_pos)
open Chart.Coordinates (total_nonneg total_norm total_smul)
open Fluctuation (gaugeForm response shell)

lemma mass_parallelogram (A B : Tree.Links N) :
    Forest.mass (A+B) + Forest.mass (A-B) = 2 * (Forest.mass A + Forest.mass B) := by
  simp only [← Chart.Coordinates.seed_mass,map_add,map_sub,Chart.sq,← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply,Pi.sub_apply]
  ring

def Mix (D : Tree.Links N →L[ℝ] Tree.Links N →L[ℝ] ℝ) (M : ℝ) :=
  ∀ A B, |D A B| ≤ M * Real.sqrt (Forest.mass A) * Real.sqrt (Forest.mass B)

variable {D : Tree.Links N →L[ℝ] Tree.Links N →L[ℝ] ℝ}

lemma polar_sum (hs : ∀ A B, D A B = D B A) (hd : ∀ A, |D A A| ≤ M * Forest.mass A)
    (A B : Tree.Links N) : 2 * |D A B| ≤ M * (Forest.mass A + Forest.mass B) := by
  have he : D (A+B) (A+B) - D (A-B) (A-B) = 4 * D A B := by
    simp only [map_sub,map_add,add_apply,sub_apply,hs B A]
    ring
  have hb := (abs_sub (D (A+B) (A+B)) (D (A-B) (A-B))).trans
    (add_le_add (hd _) (hd _))
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),← mul_add,mass_parallelogram] at hb
  linarith only [hb]

end ChargeLimit.FreeHessian
