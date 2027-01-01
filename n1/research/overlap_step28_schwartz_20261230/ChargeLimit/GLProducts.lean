import ChargeLimit.GLRegular

/-! Smooth product, sum, mass and polarization embeddings of transfer matrices. -/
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

lemma Works.add (p : Works P r h u) (q : Works Q r h u) : Works (P.add Q) r h u := by
  constructor
  intro E _ _ x R H U W y
  obtain ⟨a,b,c⟩ := p.all y
  obtain ⟨d,e,f⟩ := q.all y
  exact ⟨a.add d,b.add e,c.add f⟩

lemma Works.mul [Fintype B] (p : Works P r h u) (q : Works T r h u) :
    Works (P.mul T) r h u := by
  constructor
  intro E _ _ x R H U W y
  obtain ⟨a,b,c⟩ := p.all y
  obtain ⟨d,e,f⟩ := q.all y
  obtain ⟨g,k,_⟩ := p.all y.forward
  exact ⟨a.mul d,(g.mul e).add (b.mul d),
    (((a.mul f).add (c.mul d)).add (k.mul e)).add
      ((p.all y.backward).2.1.mul (q.all y.flip).2.1)⟩

lemma Works.mass (p : Works P r h u) : Works P.mass r h u := by
  constructor
  intro E _ _ x R H U W y
  have he : ContDiffAt ℝ ∞ (fun z => (H z:ℂ)^2) x :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp x y.h_s).pow 2
  obtain ⟨a,b,c⟩ := p.all y
  exact ⟨a.scale he,b.scale he,c.scale he⟩

lemma Works.lift {Z : Jet Sc Sc} (p : Works Z r h u) : Works Z.lift r h u := by
  constructor
  intro E _ _ x R H U W y
  obtain ⟨a,b,c⟩ := p.all y
  have hi := Smooth.const (x:=x) (1 : Mat Pol Pol)
  exact ⟨hi.scale (a () ()),hi.scale (b () ()),hi.scale (c () ())⟩

lemma works_unit (A : Type) [DecidableEq A] (r h : ℝ) (u : Space) :
    Works (Jet.unit A) r h u := by
  constructor
  intro E _ _ x R H U W y
  exact ⟨Smooth.const _,Smooth.const _,Smooth.const _⟩

end ChargeLimit.VectorLoop
