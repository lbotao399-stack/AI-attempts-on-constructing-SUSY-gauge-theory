import ChargeLimit.APPeriodic
import ChargeLimit.APWaves
import ChargeLimit.EquationAdjoint
import Paper.Gauge

/-! A periodic primitive of each longitudinal real profile in the author's chart. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}
open Dispersion (Spin Phase Momentum)
open scoped Kronecker

def primitive (cut : Lattice N) (i : Fin 4) (x : Lattice N) :=
  tone cut i x / (1 - rootOf N)

def part (s : Bool) (z : ℂ) := if s then z.im else z.re

lemma primitive_step (n : 1 < N.val) (cut x : Lattice N) (i j : Fin 4) :
    primitive cut i x - primitive cut i (x + unitStep j) =
      if j = i then tone cut i x else 0 := by
  rw [primitive,primitive,tone_step]
  split_ifs
  · have hn := sub_ne_zero.mpr (root_ne n).symm
    field_simp
  simp

lemma axis_sub (s r t : ℝ) :
    Tree.axis 2 (s-r) t = Tree.axis 2 s t * (Tree.axis 2 r t)⁻¹ := by
  unfold Tree.axis Adapter.old
  rw [sub_mul,mul_sub,sub_eq_add_neg,arc_add,Equation.arc_neg]

def gauge (cut : Lattice N) (i : Fin 4) (s : Bool) (t : ℝ) (x : Lattice N) :=
  Tree.axis 2 (part s (primitive cut i x)) t

lemma gauge_eq (n : 1 < N.val) (cut : Lattice N) (i : Fin 4) (s : Bool) (t : ℝ) :
    Tree.lift (probe i (shape cut i s)) t = gaugeTransform (gauge cut i s t) 1 := by
  funext ⟨x,j⟩
  have hh := primitive_step n cut x i j
  simp only [probe_eq,gaugeTransform,Pi.one_apply,mul_one,gauge,← axis_sub]
  congr 1
  cases s <;> simp only [part,shape,sinSite,cosSite,Bool.false_eq_true,if_false,
    if_true,← Complex.sub_re,← Complex.sub_im,hh] <;> split_ifs <;> rfl

end ChargeLimit.Screening
