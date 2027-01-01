import ChargeLimit.GXExact
import ChargeLimit.GXAssembly
import ChargeLimit.GXAdjoint

/-! The actual charged gradient, reversed gradient and Wilson second variation on the whole finite momentum space. -/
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
abbrev Fields (N : ℕ+) (I J : Type) := ArrayOp (Lattice N) I J

def gradient (N : ℕ+) (c : Root) (i j : Fin 4) (d : ℤ) : Fields N Pol Sc :=
  op N j d (gradPiece c i)

def reverse (N : ℕ+) (c : Root) (i j : Fin 4) (d : ℤ) : Fields N Sc Pol :=
  fun x y => (gradient N c i j d y x)ᴴ

def facesOp (N : ℕ+) (c : Root) (i j : Fin 4) (d : ℤ) : Fields N Pol Pol :=
  op N j d (wilsonPiece c i)

lemma gradient_swap (N : ℕ+) (c : Root) (i j : Fin 4) (d : ℤ) (x y : ℝ) :
    gradient N c i j d y x = gradient N c i j (-d) x y := by
  ext a b
  simp only [gradient,op,Matrix.of_apply,extract,gradPiece,wave_neg,neg_neg,neighbor,add_comm]

lemma routing (N : ℕ+) (j : Fin 4) (d : ℤ) :
    Routes momentum (translate N j d) (wave N j d) := fun k => wrap k j d

lemma gradient_ok (N : ℕ+) (c : Root) (i j : Fin 4) (d : ℤ) (h : ℝ) :
    Realizes (gradient N c i j d) (grad (charge c) i) momentum (translate N j d) h (wave N j d) :=
  (samples_grad c i h).realize N j d

lemma reverse_ok (N : ℕ+) (c : Root) (i j : Fin 4) (d : ℤ) (h : ℝ) :
    Realizes (reverse N c i j d) (grad (charge c) i).adj momentum (translate N j d) h (wave N j d) := by
  have hr := gradient_ok N c i j (-d) h
  rw [← inverse_shift,wave_neg] at hr
  unfold reverse
  simp only [gradient_swap N c i j d]
  exact gradient_dual hr (routing N j d)

theorem faces_ok (N : ℕ+) (c : Root) (i j : Fin 4) (d : ℤ) (h : ℝ) :
    Realizes (facesOp N c i j d) (wilson (charge c) i) momentum (translate N j d) h (wave N j d) :=
  (samples_wilson c i h).realize N j d

end ChargeLimit.VectorLoop.FiniteDet
