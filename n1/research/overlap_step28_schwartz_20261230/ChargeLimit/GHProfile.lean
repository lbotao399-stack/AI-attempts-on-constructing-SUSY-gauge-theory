import ChargeLimit.GHSymbol

/-! Smoothness of the whole shifted determinant family and of every derivative in its scalar argument. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.Holonomy

open Matrix
open Annulus (axis index boxes)
open Infrared (z)
open Screening (mesh mesh_pos)
open FiniteDet (momentum slot)
variable {N : ℕ+} {i j a b m n : Fin 4} {c : Root} {r h t s l μ : ℝ} {u v w : Space}
open MeshLimit (sample strip strip_compact strip_safe)
variable {x y : Space} {C δ m₀ : ℝ} {p : Base}

def family (i : Fin 4) (p : Base) := profile i p.1 p.2.1 p.2.2

lemma profile_s (i : Fin 4) (hu : Safe r h u)
    (hs : ∀ c, Safe r h (shift c i s u)) :
    ContDiffAt ℝ ∞ (Function.uncurry (family i)) ((r,h,u),s) := by
  unfold Function.uncurry family profile
  apply ContDiffAt.sum
  intro c _
  exact (price_s c i (r:=fun z : Data => z.1.1) (h:=fun z => z.1.2.1)
    (u:=fun z => shift c i z.2 z.1.2.2) (by fun_prop) (by fun_prop)
    (by unfold shift; fun_prop) (hs c)).sub
    (price_s c i (r:=fun z : Data => z.1.1) (h:=fun z => z.1.2.1)
      (u:=fun z => z.1.2.2) (by fun_prop) (by fun_prop) (by fun_prop) hu)

lemma iterate_s {F : Base → ℝ → ℝ} {z : Data} (hf : ContDiffAt ℝ ∞ (Function.uncurry F) z)
    (k : ℕ) : ContDiffAt ℝ ∞ (fun x : Data => iteratedDeriv k (F x.1) x.2) z := by
  induction k with
  | zero => simp only [iteratedDeriv_zero]; exact hf
  | succ k ih =>
    let G := fun x : Data => iteratedDeriv k (F x.1)
    have he : ContDiffAt ℝ ∞ (Function.uncurry G) (z,z.2) :=
      ih.comp (f:=fun x : Data × ℝ => (x.1.1,x.2)) (z,z.2) (by fun_prop)
    simp only [iteratedDeriv_succ]
    exact (he.fderiv (g:=fun x : Data => x.2) contDiffAt_snd (by simp)).clm_apply
      (contDiffAt_const (c:=(1:ℝ)))

lemma profile_global (i : Fin 4) (hh : h ≠ 0) (r : ℝ) (u : Space) :
    ContDiff ℝ ∞ (profile i r h u) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  exact (profile_s i (r:=r) (u:=u) (s:=s) (Or.inl hh) fun _ => Or.inl hh).comp
    (f:=fun t => ((r,h,u),t)) s (by fun_prop)

end ChargeLimit.VectorLoop.Holonomy
