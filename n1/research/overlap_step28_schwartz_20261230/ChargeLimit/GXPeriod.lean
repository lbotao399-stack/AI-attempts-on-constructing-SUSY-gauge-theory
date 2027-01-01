import ChargeLimit.GDAlias
import ChargeLimit.APTransfer

/-! Dependence on the phase of an internal momentum is stable under all compositions used in the gauge completion. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Infrared (z)
variable {I J K : Type} {P : Jet I J} {Q : Jet J K}
  {p : Space} {u v w : Space} {h l : ℝ} {i j : Fin 4}

structure Period (P : Jet I J) (h : ℝ) : Prop where
  base : ∀ {u v}, z 1 u = z 1 v → P.base 1 h u = P.base 1 h v
  hop : ∀ {u v}, z 1 u = z 1 v → ∀ w, P.hop 1 h u w = P.hop 1 h v w

lemma shifted (hu : z 1 u = z 1 v) (w : Space) : z 1 (u+w) = z 1 (v+w) := by
  funext i
  simp only [z,one_smul] at hu ⊢
  change Screening.phaseOf (u i + w i) = Screening.phaseOf (v i + w i)
  rw [Screening.phase_add,Screening.phase_add]
  exact congrArg (· * _) (congrFun hu i)

lemma periodic_diff (hu : z 1 u = z 1 v) : diff 1 u = diff 1 v := by
  funext a
  have ha := diff_eq 1 u a
  rw [hu] at ha
  simpa only [Complex.ofReal_one,one_mul] using ha.trans (diff_eq 1 v a).symm

lemma Period.add {R : Jet I J} (hp : Period P h) (hr : Period R h) :
    Period (P.add R) h := by
  constructor
  · intro u v e
    simp only [Jet.add,hp.base e,hr.base e]
  intro u v e w
  simp only [Jet.add,hp.hop e,hr.hop e]

lemma Period.mass (hp : Period P h) : Period P.mass h := by
  constructor
  · intro u v e
    simp only [Jet.mass,hp.base e]
  intro u v e w
  simp only [Jet.mass,hp.hop e]

lemma Period.adj (hp : Period P h) : Period P.adj h := by
  constructor
  · intro u v e
    simp only [Jet.adj,hp.base e]
  intro u v e w
  simp only [Jet.adj,hp.hop (shifted e w)]

lemma Period.mul [Fintype J] (hp : Period P h) (hq : Period Q h) :
    Period (P.mul Q) h := by
  constructor
  · intro u v e
    simp only [Jet.mul,hp.base e,hq.base e]
  intro u v e w
  simp only [Jet.mul,hp.base (shifted e w),hq.hop e,hp.hop e,hq.base e]

lemma Period.lift {R : Jet Sc Sc} (hr : Period R h) : Period R.lift h := by
  constructor
  · intro u v e
    simp only [Jet.lift,hr.base e]
  intro u v e w
  simp only [Jet.lift,hr.hop e]

end ChargeLimit.VectorLoop.FiniteDet
