import ChargeLimit.GXPeriod

/-! Periodicity of all internal momenta in Wilson, gradient, ghost and completed vector vertices. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Infrared (z)
variable {I J K : Type} {P : Jet I J} {Q : Jet J K}
  {p : Space} {u v w : Space} {h l : ℝ} {i j : Fin 4}

lemma period_unit (I : Type) [DecidableEq I] (h : ℝ) : Period (Jet.unit I) h :=
  ⟨fun _ => rfl,fun _ _ => rfl⟩

lemma period_grad (l : ℝ) (i : Fin 4) (h : ℝ) : Period (grad l i) h := by
  constructor
  · intro u v e
    simp only [grad,periodic_diff e]
  intro u v e w
  simp only [grad,e]

lemma period_wilson (l : ℝ) (i : Fin 4) (h : ℝ) : Period (wilson l i) h := by
  constructor
  · intro u v e
    simp only [wilson,bare,curl,periodic_diff e]
  intro u v e w
  simp only [wilson,faces,vertex,curl,periodic_diff e,periodic_diff (shifted e w),
    rotated,alternator,leg,e,shifted e w]

lemma period_ghost (l : ℝ) (i : Fin 4) (h : ℝ) : Period (ghost l i) h :=
  let hg := period_grad l i h
  (hg.adj.mul hg).add (period_unit Sc h).mass

lemma period_inverse (l : ℝ) (i : Fin 4) (h : ℝ) :
    Period (inverseJet (ghost l i) scalarInv) h := by
  constructor
  · exact fun e => (propagators h e).2
  intro u v e w
  simp only [inverseJet,inverseHop,(propagators h e).2,(propagators h (shifted e w)).2,
    (period_ghost l i h).hop e]

lemma period_vector (l : ℝ) (i : Fin 4) (h : ℝ) : Period (vector l i) h := by
  have hr := period_grad l i h
  have ht := (period_inverse l i h).mass
  have hc := (ht.mul ht).mul ht
  have hs := (((period_unit Sc h).add ht).add (ht.mul ht)).add hc
  exact (period_wilson l i h).add ((((hr.mul hs).mul hs).mul hr.adj).add hc.lift.mass)

end ChargeLimit.VectorLoop.FiniteDet
