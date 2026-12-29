import XuGap.Sprint27ActualSource
import BareChain
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Held coefficients on the original BareChain

Retain the entire gauge path until the coefficient has been evaluated.
The conditional auxiliary labels are averaged at that path. Real and
imaginary parts then use the same nested BareBond integrals.
-/

noncomputable section
namespace XuGap.Sprint27
open MeasureTheory
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config linkMeasure)
open ExteriorAlgebra
variable {n m : ℕ}

/-- Full lists of configurations of the prescribed dependent types. -/
def Path (z : Chain n m) : Type :=
  Chain.rec (motive := fun _ _ => Type) (Config n)
    (fun {_ j} _ _ path => path × Config j) z

def start (z : Chain n m) : Path z → Config n :=
  Chain.rec (motive := fun _ t => Path t → Config n) id
    (fun _ _ prev h => prev h.1) z

/-- At each step retain the fixed last configuration inside the finer
integral. This definition also works when the coefficient depends on every
intermediate configuration. -/
def pathOut (z : Chain n m) : (Path z → ℝ) → Config m → ℝ :=
  Chain.rec (motive := fun j t => (Path t → ℝ) → Config j → ℝ) id
    (fun _ w prev f V => w.out (prev (fun h => f (h,V))) V) z

theorem pathOut_start (z : Chain n m) (f : Config n → ℝ) :
    pathOut z (fun h => f (start z h)) = z.out f := by
  induction z with
  | stay => rw [Chain.out]; rfl
  | step z w ih =>
    funext V
    rw [Chain.out]
    change w.out (pathOut z (fun h => f (start z h))) V = _
    rw [ih]

def complexOut (z : Chain n m) (f : Config n → ℂ) (V : Config m) : ℂ :=
  (z.out (fun U => (f U).re) V : ℂ) + (z.out (fun U => (f U).im) V : ℂ) * Complex.I

def pathComplex (z : Chain n m) (f : Path z → ℂ) (V : Config m) : ℂ :=
  (pathOut z (fun h => (f h).re) V : ℂ) + (pathOut z (fun h => (f h).im) V : ℂ) * Complex.I

theorem pathComplex_start (z : Chain n m) (f : Config n → ℂ) :
    pathComplex z (fun h => f (start z h)) = complexOut z f := by
  funext V
  rw [pathComplex, pathOut_start z (fun U => (f U).re), pathOut_start z (fun U => (f U).im)]
  rfl

theorem complexOut_re (z : Chain n m) (f : Config n → ℂ) (V : Config m) :
    (complexOut z f V).re = z.out (fun U => (f U).re) V := by
  simp [complexOut]

theorem complexOut_integral (z : Chain n m) (f : Config n → ℂ) (hf : Measurable f)
    (hi : Integrable f (linkMeasure n)) :
    Integrable (complexOut z f) (linkMeasure m) ∧
    (∫ V, complexOut z f V ∂linkMeasure m) = ∫ U, f U ∂linkMeasure n := by
  obtain ⟨_, ir, er⟩ := chain_integral z (fun U => (f U).re) hf.re hi.re
  obtain ⟨_, ii, ei⟩ := chain_integral z (fun U => (f U).im) hf.im hi.im
  have r : Integrable (fun V => (z.out (fun U => (f U).re) V : ℂ)) (linkMeasure m) :=
    ir.ofReal
  have i : Integrable (fun V => (z.out (fun U => (f U).im) V : ℂ)) (linkMeasure m) :=
    ii.ofReal
  refine ⟨r.add (i.mul_const Complex.I), ?_⟩
  unfold complexOut
  rw [integral_add r (i.mul_const Complex.I), integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, er, ei]
  exact integral_re_add_im hi

variable {T V W α : Type} [AddCommGroup T] [Module ℂ T] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [MeasurableSpace α]

/-- A common gauge chain and conditional label law with a possibly singular
history-dependent composite column. -/
structure Aux (z : Chain n m) (α V W : Type) [MeasurableSpace α] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] where
  law : Path z → Measure α
  prob : ∀ h, IsProbabilityMeasure (law h)
  column : Path z → α → V →ₗ[ℂ] W

variable {z : Chain n m}

/-- A held ordered coefficient. For nonempty output words this is a nested
integral expression. Its analytic integrability is a separate question. -/
def held (a : Aux z α V W) (g : Config n → ℂ) (J : List (Module.Dual ℂ T))
    (L : List (PairData V)) (p : Config n → Grass (T × V)) (K : List (Module.Dual ℂ W)) :
    Config m → ℂ :=
  pathComplex z fun h => g (start z h) * ∫ u,
    coeff K (extract J (reset L (a.column h u) (p (start z h)))) ∂a.law h

theorem held_move (a : Aux z α V W) (g : Config n → ℂ) (J : List (Module.Dual ℂ T))
    (L : List (PairData V)) (p : Config n → Grass (T × V)) (K : List (Module.Dual ℂ W)) :
    held a g J L p K = pathComplex z fun h => g (start z h) * ∫ u,
      coeff (K.map fun d => d.comp (a.column h u))
        (contact (inverseList L) * extract J (p (start z h))) ∂a.law h := by
  unfold held
  simp_rw [move_tags, coeff_map]

def fineRead (g : Config n → ℂ) (J : List (Module.Dual ℂ T))
    (p : Config n → Grass (T × V)) (U : Config n) :=
  g U * coeff J (map (fstTag T V) (p U))

theorem held_empty (a : Aux z α V W) (g : Config n → ℂ) (J : List (Module.Dual ℂ T))
    (L : List (PairData V)) (p : Config n → Grass (T × V)) :
    held a g J L p [] = complexOut z (fineRead g J p) := by
  rw [held, ← pathComplex_start]
  apply congrArg (pathComplex z)
  funext h
  letI := a.prob h
  simp [empty_return, integral_const, Measure.real, fineRead]

theorem held_integral (a : Aux z α V W) (g : Config n → ℂ) (J : List (Module.Dual ℂ T))
    (L : List (PairData V)) (p : Config n → Grass (T × V))
    (hf : Measurable (fineRead g J p)) (hi : Integrable (fineRead g J p) (linkMeasure n)) :
    Integrable (held a g J L p []) (linkMeasure m) ∧
    (∫ Y, held a g J L p [] Y ∂linkMeasure m) = ∫ U, fineRead g J p U ∂linkMeasure n := by
  rw [held_empty]
  exact complexOut_integral z _ hf hi

end XuGap.Sprint27
end

#print axioms XuGap.Sprint27.pathOut_start
#print axioms XuGap.Sprint27.pathComplex_start
#print axioms XuGap.Sprint27.complexOut_re
#print axioms XuGap.Sprint27.complexOut_integral
#print axioms XuGap.Sprint27.held_move
#print axioms XuGap.Sprint27.held_empty
#print axioms XuGap.Sprint27.held_integral
