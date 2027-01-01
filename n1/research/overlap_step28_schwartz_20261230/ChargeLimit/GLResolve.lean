import ChargeLimit.GLComponents
import ChargeLimit.GLInverse

/-! Local regularity of the true inverse and covariant finite geometric series through the differentiated regulator. -/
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

def Good (F : Symbol A) (r h : ℝ) (u : Space) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {R H : E → ℝ} {U W : E → Space}, Point x R H U W r h u →
    Smooth (fun y => F (R y) (H y) (U y)) x

lemma Good.hop [Fintype A] (f : Good F r h u) (p : Works J r h u)
    (y : Point x R H U W r h u) :
    Smooth (fun a => inverseHop J F (R a) (H a) (U a) (W a)) x :=
  (((f y.forward).mul (p.all y).2.1).mul (f y)).neg

lemma Good.resolve [Fintype A] (f : Good F r h u) (p : Works J r h u) :
    Works (inverseJet J F) r h u := by
  constructor
  intro E _ _ x R H U W y
  have g := f y
  have a := f.hop p y
  have b := f.hop p y.flip
  have c := (p.all y).2.2.mul g
  have d := (p.all y.forward).2.1.mul a
  have e := (p.all y.backward).2.1.mul b
  exact ⟨g,a,(g.mul ((c.add d).add e)).neg⟩

lemma good_scalar (hs : Safe r h u) : Good scalarInv r h u := by
  intro E _ _ x R H U W y
  have hn : (denom (R x) (H x) (U x):ℂ) ≠ 0 := by
    rw [y.r_eq,y.h_eq,y.u_eq]
    exact_mod_cast hs.pos.ne'
  exact (Smooth.const _).scale ((cast_smooth (denom_smooth y)).inv hn)

lemma works_completion (l : ℝ) (i : Fin 4) (hs : Safe r h u) :
    Works (completion l i) r h u := by
  have R := works_grad l r h i u
  have T : Works (regulator l i) r h u := (Good.resolve (good_scalar hs) (works_ghost l r h i u)).mass
  have Y := T.mul T
  have Z := Y.mul T
  have S := (((works_unit Sc r h u).add T).add Y).add Z
  exact (((R.mul S).mul S).mul R.adj).add Z.lift.mass

end ChargeLimit.VectorLoop
