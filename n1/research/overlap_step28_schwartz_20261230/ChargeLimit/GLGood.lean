import ChargeLimit.GLResolve
import ChargeLimit.GLVectorInv

/-! Smoothness of the vector inverse at every safe base, including the two corners in the radial charts. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {A B D : Type}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {R H : E → ℝ} {U V W : E → Space}
variable {P Q : Jet A B} {T : Jet B D}
variable {J : Jet A A} {F : Symbol A}

lemma smooth_outer (y : Point x R H U W r h u) :
    Smooth (fun z => outer (R z) (U z)) x := by
  simp only [← grad_outer 0 0 _ (0:ℝ)]
  have g := (works_grad 0 r 0 0 u).all (Point.mk y.r_s
    (contDiffAt_const (c:=(0:ℝ))) y.u_s y.w_s y.r_eq rfl y.u_eq y.w_eq)
  exact g.1.mul g.1.adj

lemma lap_smooth (hr : ContDiffAt ℝ ∞ R x) (hu : ContDiffAt ℝ ∞ U x) :
    ContDiffAt ℝ ∞ (fun z => lap (R z) (U z)) x :=
  contDiffAt_const.mul (Infrared.even_smooth hr hu)

lemma smooth_masses (hs : Safe r h u) (y : Point x R H U W r h u) :
    ContDiffAt ℝ ∞ (fun z => transverse (R z) (H z) (U z)) x ∧
    ContDiffAt ℝ ∞ (fun z => longitudinal (R z) (H z) (U z)) x ∧
    ContDiffAt ℝ ∞ (fun z => parallelMass (R z) (H z) (U z)) x := by
  have hl := lap_smooth y.r_s y.u_s
  have hn : denom (R x) (H x) (U x) ≠ 0 := by rw [y.r_eq,y.h_eq,y.u_eq]; exact hs.pos.ne'
  have hf : ContDiffAt ℝ ∞ (fun z => fraction (R z) (H z) (U z)) x :=
    (y.h_s.pow 2).div (denom_smooth y) hn
  have ha := hl.add ((y.h_s.pow 2).mul (hf.pow 3))
  have hb : ContDiffAt ℝ ∞ (fun z => longitudinal (R z) (H z) (U z)) x :=
    ((((contDiffAt_const.add hf).add (hf.pow 2)).add (hf.pow 3)).pow 2).sub contDiffAt_const
  exact ⟨ha,hb,ha.add (hb.mul hl)⟩

lemma good_vector (hs : Safe r h u) : Good vectorInv r h u := by
  intro E _ _ x R H U W y
  obtain ⟨a,b,d⟩ := smooth_masses hs y
  have ha : (transverse (R x) (H x) (U x):ℂ) ≠ 0 := by
    rw [y.r_eq,y.h_eq,y.u_eq]; exact_mod_cast hs.transverse_pos.ne'
  have hd : (parallelMass (R x) (H x) (U x):ℂ) ≠ 0 := by
    rw [y.r_eq,y.h_eq,y.u_eq]; exact_mod_cast hs.parallel_pos.ne'
  unfold vectorInv
  simp only [div_eq_mul_inv]
  exact ((Smooth.const (1:Mat Pol Pol)).sub ((smooth_outer y).scale
    ((cast_smooth b).mul ((cast_smooth d).inv hd)))).scale ((cast_smooth a).inv ha)

end ChargeLimit.VectorLoop
