import ChargeLimit.GMTube

/-! At positive mass, radial limits allow an arbitrary external shift, even when both momenta are close to zero. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.MeshLimit

open Annulus (axis index cell boxes)
open Screening (mesh mesh_pos)
open FiniteDet (momentum corner)
variable {i j : Fin 4} {r s t l h g μ L C D δ : ℝ} {x y u v w : Space}
  {p : Base} {N : ℕ+} {k : Lattice N}
variable {A B K : Type} {P Q : Jet A B} {T : Jet B K} {J : Jet A A} {F : Symbol A}

def Radial (P : Jet A B) (h : ℝ) : Prop := ∀ u w,
    Smooth (fun t => P.base t h u) 0 ∧ Smooth (fun t => P.hop t h u w) 0 ∧
    Smooth (fun t => P.both t h u w) 0

lemma Radial.add (p : Radial P h) (q : Radial Q h) : Radial (P.add Q) h := by
  intro u w
  obtain ⟨a,b,c⟩ := p u w
  obtain ⟨d,e,f⟩ := q u w
  exact ⟨a.add d,b.add e,c.add f⟩

lemma Radial.mul [Fintype B] (p : Radial P h) (q : Radial T h) : Radial (P.mul T) h := by
  intro u w
  obtain ⟨a,b,c⟩ := p u w
  obtain ⟨d,e,f⟩ := q u w
  obtain ⟨g,k,_⟩ := p (u+w) (-w)
  exact ⟨a.mul d,(g.mul e).add (b.mul d),
    (((a.mul f).add (c.mul d)).add (k.mul e)).add
      ((p (u-w) w).2.1.mul (q u (-w)).2.1)⟩

lemma Radial.adj (p : Radial P h) : Radial P.adj h := fun u w =>
  ⟨(p u w).1.adj,(p (u+w) (-w)).2.1.adj,(p u w).2.2.adj⟩

lemma Radial.mass (p : Radial P h) : Radial P.mass h := by
  intro u w
  have he : ContDiffAt ℝ ∞ (fun _ : ℝ => (h:ℂ)^2) 0 := contDiffAt_const
  obtain ⟨a,b,c⟩ := p u w
  exact ⟨a.scale he,b.scale he,c.scale he⟩

lemma Radial.lift {Z : Jet Sc Sc} (p : Radial Z h) : Radial Z.lift h := by
  intro u w
  obtain ⟨a,b,c⟩ := p u w
  have hi := Smooth.const (x:=(0:ℝ)) (1 : Mat Pol Pol)
  exact ⟨hi.scale (a () ()),hi.scale (b () ()),hi.scale (c () ())⟩

lemma radial_unit (A : Type) [DecidableEq A] (h : ℝ) : Radial (Jet.unit A) h :=
  fun _ _ => ⟨Smooth.const _,Smooth.const _,Smooth.const _⟩

end ChargeLimit.VectorLoop.MeshLimit
