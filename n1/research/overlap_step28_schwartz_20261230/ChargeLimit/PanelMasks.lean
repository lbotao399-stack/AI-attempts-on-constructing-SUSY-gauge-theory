import ChargeLimit.PanelJerk

/-! Only finitely many third derivative estimates are required over the compact unit ball. -/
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

open TraceBound (rows cols)

lemma compact_third (u v : Box) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ b : Box, ‖b‖ ≤ 1 → thirdNorm (localH u v) b ≤ m := by
  have he : Continuous (fun b => thirdNorm (localH u v) b) :=
    continuous_iff_continuousAt.mpr fun _ => jerk_cont (localH_smooth u v).contDiffAt
  obtain ⟨b,_,h⟩ := (isCompact_closedBall (0:Box) 1).exists_isMaxOn
    ⟨0,mem_closedBall_self zero_le_one⟩ he.continuousOn
  refine ⟨_,third_nonneg (localH u v) b,fun y hy => h ?_⟩
  rwa [mem_closedBall,dist_zero_right]

def ThirdBound (M : ℝ) := ∀ {N : ℕ+} (i j : I N) (p : Face N) (b : Box),
  ‖b‖ ≤ 1 → thirdNorm (localH (probe i p) (probe j p)) b ≤ M

lemma uniform_third : ∃ M : ℝ, 0 < M ∧ ThirdBound M := by
  choose m hm hu using fun a b : Pattern => compact_third (maskBox a) (maskBox b)
  refine ⟨1 + ∑ a, ∑ b, m a b,add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hm _ _),?_⟩
  intro N i j p y hy
  obtain ⟨a,ha⟩ := pattern i p
  obtain ⟨b,hb⟩ := pattern j p
  rw [ha,hb]
  exact (hu a b y hy).trans (le_add_of_nonneg_of_le zero_le_one
    ((Finset.single_le_sum (f:=m a) (fun _ _ => hm _ _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f:=fun i => ∑ j, m i j)
        (fun _ _ => Finset.sum_nonneg fun _ _ => hm _ _) (Finset.mem_univ a))))

end ChargeLimit.FreeHessian
