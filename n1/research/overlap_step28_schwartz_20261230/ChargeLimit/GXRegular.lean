import ChargeLimit.GXContinuous
import ChargeLimit.GXNonzero
import ChargeLimit.GXLoop

/-! Jointly nonvanishing determinants on an open two-amplitude neighborhood, for every colour at once. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
open Screening (mesh mesh_pos)
open Propagator (label)
variable {N : ℕ+} {q : Lattice N} {d : ℤ}
variable {c : Root}

lemma ghost_cont (N : ℕ+) (c : Root) (i j : Fin 4) (h : ℝ) (d : ℤ) :
    Continuous (fun z : Plane => ghostMatrix N c i j h d z.1 z.2) :=
  ((rev_cont N c i j d).matrix_mul (grad_cont N c i j d)).add continuous_const

lemma two {I J K : Type} [Fintype J]
    {a : Plane → Mat I J} {b : Plane → Mat J K} {x : Plane}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) :
    ContinuousAt (fun z => a z * b z) x :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (ha.prodMk hb)

def Here {E : Type} [TopologicalSpace E] (f : ℝ → ℝ → E) :=
  ContinuousAt (fun z : Plane => f z.1 z.2) (0,0)

lemma Here.add {E : Type} [TopologicalSpace E] [Add E] [ContinuousAdd E]
    {f g : ℝ → ℝ → E} (h : Here f) (k : Here g) :
    Here (fun x y => f x y + g x y) := ContinuousAt.add h k

lemma Here.mul {I J K : Type} [Fintype J]
    {f : ℝ → ℝ → Mat I J} {g : ℝ → ℝ → Mat J K} (h : Here f) (k : Here g) :
    Here (fun x y => f x y * g x y) := two h k

lemma Here.scale {E : Type} [TopologicalSpace E] [SMul ℂ E] [ContinuousConstSMul ℂ E]
    {f : ℝ → ℝ → E} (h : Here f) (a : ℂ) :
    Here (fun x y => a • f x y) := ContinuousAt.const_smul h a

lemma Here.inv {I : Type} [Fintype I] [DecidableEq I] {f : ℝ → ℝ → Mat I I}
    (h : Here f) (hn : (f 0 0).det ≠ 0) : Here (fun x y => (f x y)⁻¹) := by
  have hi : ContinuousAt Ring.inverse (f 0 0).det := by
    simp_rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hn
  exact (continuousAt_matrix_inv _ hi).comp (f:=fun z : Plane => f z.1 z.2) h

lemma Here.lift {M : Type} [Fintype M] [DecidableEq M] {g : ArrayOp M Sc Sc}
    (h : Here g) : Here (fun x y => copies (g x y)) :=
  (copies_cont M).continuousAt.comp (f:=fun z : Plane => g z.1 z.2) h

lemma Here.completion {M : Type} [Fintype M] [DecidableEq M]
    {r : ArrayOp M Pol Sc} {s : ArrayOp M Sc Pol} {g : ArrayOp M Sc Sc}
    (hr : Here r) (hs : Here s) (hg : Here g) (hn : (g 0 0).det ≠ 0) (h : ℝ) :
    Here (completionOp r s g h) := by
  have ht : Here (regOp g h) := (hg.inv hn).scale _
  have h₂ := ht.mul ht
  have hc : Here (cubeOp (regOp g h)) := h₂.mul ht
  have h₁ : Here (fun _ _ => (1 : Mat (M × Sc) (M × Sc))) := continuousAt_const
  have hp : Here (seriesOp (regOp g h)) := ((h₁.add ht).add h₂).add hc
  exact (((hr.mul hp).mul hp).mul hs).add (hc.lift.scale _)

lemma vector_cont (N : ℕ+) (c : Root) (i j : Fin 4) (hh : h ≠ 0) (d : ℤ) :
    ContinuousAt (fun z : Plane => vectorMatrix N c i j h d z.1 z.2) (0,0) := by
  have hg : Here (ghostMatrix N c i j h d) := (ghost_cont ..).continuousAt
  have hr : Here (gradient N c i j d) := (grad_cont ..).continuousAt
  have hs : Here (reverse N c i j d) := (rev_cont ..).continuousAt
  have ht : Here (facesOp N c i j d) := (face_cont ..).continuousAt
  exact ht.add (hr.completion hs hg (nonzero N c i j hh d).1 h)

theorem regular (N : ℕ+) (i j : Fin 4) (hh : h ≠ 0) (d : ℤ) :
    ∀ᶠ z : Plane in 𝓝 (0,0), ∀ c, (ghostMatrix N c i j h d z.1 z.2).det ≠ 0 ∧
      (vectorMatrix N c i j h d z.1 z.2).det ≠ 0 := by
  apply eventually_all.mpr
  intro c
  obtain ⟨a,b⟩ := nonzero N c i j hh d
  exact (((ghost_cont N c i j h d).matrix_det.continuousAt (x:=(0,0))).eventually_ne a).and
    ((continuous_id.matrix_det.continuousAt.comp (vector_cont N c i j hh d)).eventually_ne b)

end ChargeLimit.VectorLoop.FiniteDet
