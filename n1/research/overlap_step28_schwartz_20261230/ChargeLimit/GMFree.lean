import ChargeLimit.GMRadial

/-! Massive radial regularity of the exact ghost completion for arbitrarily shifted momenta. -/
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

def Free (F : Symbol A) (h : ℝ) := ∀ u, Smooth (fun r => F r h u) 0

lemma free (hf : ∀ u, Good F 0 h u) : Free F h := by
  intro u
  have he : Point (0:ℝ) id (fun _ => h) (fun _ => u) (fun _ => 0) 0 h u :=
    ⟨contDiffAt_id,contDiffAt_const,contDiffAt_const,contDiffAt_const,rfl,rfl,rfl,rfl⟩
  exact hf u he

lemma Free.hop [Fintype A] (f : Free F h) (p : Radial J h) (u w : Space) :
    Smooth (fun r => inverseHop J F r h u w) 0 :=
  (((f (u+w)).mul (p u w).2.1).mul (f u)).neg

lemma Free.resolve [Fintype A] (f : Free F h) (p : Radial J h) :
    Radial (inverseJet J F) h := by
  intro u w
  have g := f u
  have a := f.hop p u w
  have b := f.hop p u (-w)
  have c := (p u w).2.2.mul g
  have d := (p (u+w) (-w)).2.1.mul a
  have e := (p (u-w) w).2.1.mul b
  exact ⟨g,a,(g.mul ((c.add d).add e)).neg⟩

lemma gradient (l h : ℝ) (i : Fin 4) : Radial (grad l i) h := by
  intro u w
  have hr : ContDiffAt ℝ ∞ (fun x : ℝ => x) 0 := contDiffAt_id
  have hu : ContDiffAt ℝ ∞ (fun _ : ℝ => u) 0 := contDiffAt_const
  refine ⟨fun a _ => (diff_smooth hr hu a).neg,fun a _ =>
    contDiffAt_const.mul (z_component hr hu a),fun a _ => ?_⟩
  exact (((cast_smooth hr).mul contDiffAt_const).mul contDiffAt_const).mul (z_component hr hu a)

lemma gh (l h : ℝ) (i : Fin 4) : Radial (ghost l i) h :=
  let p := gradient l h i
  (p.adj.mul p).add (radial_unit Sc h).mass

lemma mass_completion (l : ℝ) (hh : h ≠ 0) (i : Fin 4) : Radial (completion l i) h := by
  have R := gradient l h i
  have T : Radial (regulator l i) h :=
    ((free (F:=scalarInv) (fun _ => good_scalar (Or.inl hh))).resolve (gh l h i)).mass
  have Y := T.mul T
  have Z := Y.mul T
  have S := (((radial_unit Sc h).add T).add Y).add Z
  exact (((R.mul S).mul S).mul R.adj).add Z.lift.mass

end ChargeLimit.VectorLoop.MeshLimit
