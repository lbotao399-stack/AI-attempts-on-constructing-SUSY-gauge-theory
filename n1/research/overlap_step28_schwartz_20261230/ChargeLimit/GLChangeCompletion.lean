import ChargeLimit.GLChangeGradient
import ChargeLimit.GLChangeInverse
import ChargeLimit.GLChangeWilson

/-! Every differentiated regulator power is scale invariant before insertion factors. The two terms of the vector operator have equal degree. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {A B D : Type} {P Q : Jet A B} {T : Jet B D} {J : Jet A A} {F : Symbol A}
variable {e : Change} {a b : ℂ}

lemma scale_cube {P : Jet Sc Sc} (p : Scales e P 1) : Scales e (cube P) 1 := by
  have he := (p.mul p).mul p
  rw [one_mul,one_mul] at he
  exact he

lemma scale_series {P : Jet Sc Sc} (p : Scales e P 1) : Scales e (series P) 1 := by
  have he := p.mul p
  rw [one_mul] at he
  exact (((scale_unit e Sc).add p).add he).add (scale_cube p)

lemma Change.reg (e : Change) (l : ℝ) (i : Fin 4) : Scales e (regulator l i) 1 := by
  have h : e.c^2*e.d^2 = 1 := by rw [mul_comm,e.sq]
  have ht := ((e.ghost_law l i).inverse e.scalar h).mass
  rw [h] at ht
  exact ht

lemma Change.finish (e : Change) (l : ℝ) (i : Fin 4) :
    Scales e (completion l i) (e.c^2) := by
  have hg := e.gradient l i
  have ht := e.reg l i
  have hs := scale_series ht
  have ha := ((hg.mul hs).mul hs).mul hg.adj
  rw [e.star_c,mul_one,mul_one,← pow_two] at ha
  have hb := (scale_cube ht).lift.mass
  rw [mul_one] at hb
  exact ha.add hb

lemma Change.vector_law (e : Change) (l : ℝ) (i : Fin 4) :
    Scales e (vector l i) (e.c^2) :=
  (e.wilson l i).add (e.finish l i)

end ChargeLimit.VectorLoop
