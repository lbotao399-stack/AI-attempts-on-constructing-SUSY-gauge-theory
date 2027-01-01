import ChargeLimit.VertexEntries

/-! The finitely many local test masks include all repeated periodic edge appearances. -/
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

abbrev Pattern := Fin 4 → Fin 3 → Bool

def maskBox (m : Pattern) : Box := fun k a => if m k a then 1 else 0

lemma pattern (i : I N) (p : Face N) : ∃ m : Pattern, probe i p = maskBox m := by
  refine ⟨fun k a => decide (idx N i = (slot p k,a)),?_⟩
  rw [probe,grab,LinearMap.comp_apply,extend_axis]
  funext k a
  change (if idx N i = (slot p k,a) then (1:ℝ) else 0) = _
  simp [maskBox]

lemma off {i : I N} {p : Face N} (h : ¬ visits p (idx N i).1) : probe i p = 0 := by
  rw [probe,grab,LinearMap.comp_apply,extend_axis]
  exact congrArg Prod.snd (Chart.outside p h)

def costBox (u v : Box) :=
  ‖fderiv ℝ (localH u v) 0‖ + ‖hessian (localH u v) 0‖

lemma uniform :
    ∃ M : ℝ, 0 < M ∧ ∀ {N : ℕ+} (i j : I N) (p : Face N),
      costBox (probe i p) (probe j p) ≤ M := by
  let m (a b : Pattern) := costBox (maskBox a) (maskBox b)
  have hm (a b : Pattern) : 0 ≤ m a b := by unfold m costBox; positivity
  refine ⟨1 + ∑ a, ∑ b, m a b,add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hm _ _),?_⟩
  intro N i j p
  obtain ⟨a,ha⟩ := pattern i p
  obtain ⟨b,hb⟩ := pattern j p
  rw [ha,hb]
  exact le_add_of_nonneg_of_le zero_le_one
    ((Finset.single_le_sum (f:=m a) (fun _ _ => hm _ _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f:=fun i => ∑ j, m i j)
        (fun _ _ => Finset.sum_nonneg fun _ _ => hm _ _) (Finset.mem_univ a)))

end ChargeLimit.FreeHessian
