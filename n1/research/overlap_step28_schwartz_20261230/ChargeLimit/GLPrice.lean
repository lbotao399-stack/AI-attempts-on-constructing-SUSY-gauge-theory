import ChargeLimit.GLInserts

/-! Mixed trace per incoming momentum and its regularity, with factor one-half only for the vector determinant. -/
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

def contact [Fintype A] (J : Jet A A) (F : Symbol A) (r h : ℝ) (u w : Space) :=
  trace (F r h u * J.both r h u w)

def bubble [Fintype A] (J : Jet A A) (F : Symbol A) (r h : ℝ) (u w : Space) :=
  trace (F r h u * J.hop r h (u+w) (-w) * F r h (u+w) * J.hop r h u w)

def price [Fintype A] (J : Jet A A) (F : Symbol A) (r h : ℝ) (u w : Space) :=
  contact J F r h u w - bubble J F r h u w

def charged (l : ℝ) (i : Fin 4) (r h : ℝ) (u w : Space) :=
  (price (vector l i) vectorInv r h u w / 2 - price (ghost l i) scalarInv r h u w).re

def total (i j : Fin 4) (r h : ℝ) (u : Space) (s : ℝ) :=
  ∑ c, charged (charge c) i r h u (s • axis j)

lemma price_s [Fintype A] (f : Good F r h u) (p : Works J r h u)
    (y : Point x R H U W r h u) :
    ContDiffAt ℝ ∞ (fun z => price J F (R z) (H z) (U z) (W z)) x :=
  ((f y).mul (p.all y).2.2).trace.sub
    (((((f y).mul (p.all y.forward).2.1).mul (f y.forward)).mul (p.all y).2.1).trace)

lemma charged_s (l : ℝ) (i : Fin 4) (hs : Safe r h u) (y : Point x R H U W r h u) :
    ContDiffAt ℝ ∞ (fun z => charged l i (R z) (H z) (U z) (W z)) x :=
  Complex.reCLM.contDiff.contDiffAt.comp x
    (((price_s (good_vector hs) (works_vector l i hs) y).div_const 2).sub
      (price_s (good_scalar hs) (works_ghost l r h i u) y))

end ChargeLimit.VectorLoop
