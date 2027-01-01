import ChargeLimit.GLSmooth

/-! Local regularity of each Fourier transfer at zero external momentum, stable under the adjoint. -/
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

structure Point {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E)
    (R H : E → ℝ) (U W : E → Space) (r h : ℝ) (u : Space) : Prop where
  r_s : ContDiffAt ℝ ∞ R x
  h_s : ContDiffAt ℝ ∞ H x
  u_s : ContDiffAt ℝ ∞ U x
  w_s : ContDiffAt ℝ ∞ W x
  r_eq : R x = r
  h_eq : H x = h
  u_eq : U x = u
  w_eq : W x = 0

lemma Point.forward (y : Point x R H U W r h u) :
    Point x R H (fun x => U x + W x) (fun x => -W x) r h u :=
  ⟨y.r_s,y.h_s,y.u_s.add y.w_s,y.w_s.neg,y.r_eq,y.h_eq,
    by rw [y.w_eq,y.u_eq,add_zero],by rw [y.w_eq,neg_zero]⟩

lemma Point.backward (y : Point x R H U W r h u) :
    Point x R H (fun x => U x - W x) W r h u :=
  ⟨y.r_s,y.h_s,y.u_s.sub y.w_s,y.w_s,y.r_eq,y.h_eq,by rw [y.w_eq,y.u_eq,sub_zero],y.w_eq⟩

lemma Point.flip (y : Point x R H U W r h u) :
    Point x R H U (fun x => -W x) r h u :=
  ⟨y.r_s,y.h_s,y.u_s,y.w_s.neg,y.r_eq,y.h_eq,y.u_eq,by rw [y.w_eq,neg_zero]⟩

structure Works (P : Jet A B) (r h : ℝ) (u : Space) : Prop where
  all : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
      {R H : E → ℝ} {U W : E → Space}, Point x R H U W r h u →
    Smooth (fun y => P.base (R y) (H y) (U y)) x ∧
    Smooth (fun y => P.hop (R y) (H y) (U y) (W y)) x ∧
    Smooth (fun y => P.both (R y) (H y) (U y) (W y)) x

lemma Works.adj (p : Works P r h u) : Works P.adj r h u := by
  constructor
  intro E _ _ x R H U W y
  exact ⟨(p.all y).1.adj,(p.all y.forward).2.1.adj,(p.all y).2.2.adj⟩

end ChargeLimit.VectorLoop
