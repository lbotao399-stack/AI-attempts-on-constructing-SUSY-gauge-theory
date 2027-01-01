import ChargeLimit.GMFree

/-! Radial smoothness at zero at an arbitrary fixed external transfer, including the lowest periodic modes. -/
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

lemma face (l h : ℝ) (i : Fin 4) : Radial (wilson l i) h := by
  intro u w
  have hr : ContDiffAt ℝ ∞ (fun x : ℝ => x) 0 := contDiffAt_id
  have hu : ContDiffAt ℝ ∞ (fun _ : ℝ => u) 0 := contDiffAt_const
  have hw : ContDiffAt ℝ ∞ (fun _ : ℝ => w) 0 := contDiffAt_const
  refine ⟨fun a b => ?_,fun a b => ?_,fun a b => ?_⟩
  · exact faces_s (F:=fun r m n => star (curl r u a m n) * curl r u b m n)
      fun m n => (star_s (curl_s hr hu a m n)).mul (curl_s hr hu b m n)
  · exact faces_s (F:=fun r => vertex l i r u w a b) (vertex_s hr hu hw l i a b)
  exact faces_s (F:=fun r => seagull l i r u w a b) (seagull_s hr hu hw l i a b)

lemma priced [Fintype A] (f : Free F h) (p : Radial J h) (u w : Space) :
    ContDiffAt ℝ ∞ (fun r => price J F r h u w) 0 :=
  ((f u).mul (p u w).2.2).trace.sub
    (((((f u).mul (p (u+w) (-w)).2.1).mul (f (u+w))).mul (p u w).2.1).trace)

lemma charged_zero (l : ℝ) (hh : h ≠ 0) (i : Fin 4) (u w : Space) :
    ContDiffAt ℝ ∞ (fun r => charged l i r h u w) 0 := by
  have hv := free (F:=vectorInv) (h:=h) (fun _ => good_vector (Or.inl hh))
  have hs := free (F:=scalarInv) (h:=h) (fun _ => good_scalar (Or.inl hh))
  exact Complex.reCLM.contDiff.contDiffAt.comp 0
    (((priced hv ((face l h i).add (mass_completion l hh i)) u w).div_const 2).sub
      (priced hs (gh l h i) u w))

theorem origin (hh : h ≠ 0) (i j : Fin 4) (u : Space) (s : ℝ) :
    ContDiffAt ℝ ∞ (fun r => total i j r h u s) 0 :=
  ContDiffAt.sum fun c _ => charged_zero (charge c) hh i u (s • axis j)

end ChargeLimit.VectorLoop.MeshLimit
