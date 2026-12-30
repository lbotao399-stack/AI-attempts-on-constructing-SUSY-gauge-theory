import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import WeakCommutant

open MeasureTheory Set Filter Complex
open scoped InnerProductSpace Topology ComplexConjugate
namespace DotD12Cone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

/-- Characteristic functions add for actual finite positive measures. -/
theorem charFun_add (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (x : E) :
    charFun (μ + ν) x = charFun μ x + charFun ν x := by
  simp only [charFun_apply]
  apply integral_add_measure <;>
    exact (integrable_const (1 : ℝ)).mono (by fun_prop) (by simp)

/-- The signed transform identifies the equality of cross sums of
finite positive measures, by the actual characteristic-function
uniqueness theorem rather than an assumed Fourier inversion. -/
theorem cross_sum (p m q n : Measure E)
    [IsFiniteMeasure p] [IsFiniteMeasure m] [IsFiniteMeasure q] [IsFiniteMeasure n]
    (h : ∀ x, charFun p x - charFun m x = charFun q x - charFun n x) :
    p + n = m + q := by
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_add,charFun_add]
  linear_combination h x

/-- The same transform on opposite supports forces equality of
the positive and negative parts off the intersection point. -/
theorem off_origin_cancel (p m q n : Measure E) (C D : Set E)
    (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hp : p.restrict C = p) (hm : m.restrict C = m)
    (hq : q.restrict D = q) (hn : n.restrict D = n)
    (hCD : C ∩ D ⊆ {0}) (he : p + n = m + q) :
    p.restrict ({0}ᶜ : Set E) = m.restrict ({0}ᶜ : Set E) := by
  let S : Set E := ({0}ᶜ : Set E) ∩ C
  have hS : MeasurableSet S := (measurableSet_singleton 0).compl.inter hC
  have hSD : S ∩ D = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx.1.1 (hCD ⟨hx.1.2,hx.2⟩)
  have hqS : q.restrict S = 0 := by
    rw [← hq,Measure.restrict_restrict hS,hSD,Measure.restrict_empty]
  have hnS : n.restrict S = 0 := by
    rw [← hn,Measure.restrict_restrict hS,hSD,Measure.restrict_empty]
  have hh := congrArg (fun μ : Measure E => μ.restrict S) he
  rw [Measure.restrict_add,Measure.restrict_add,hqS,hnS,add_zero,add_zero] at hh
  calc
    p.restrict ({0}ᶜ : Set E) = p.restrict S := by
      conv_lhs => rw [← hp]
      rw [Measure.restrict_restrict (measurableSet_singleton 0).compl]
    _ = m.restrict S := hh
    _ = m.restrict ({0}ᶜ : Set E) := by
      conv_rhs => rw [← hm]
      rw [Measure.restrict_restrict (measurableSet_singleton 0).compl]

/-- If the signed parts cancel away from zero, their transform is constant. -/
theorem signed_constant (p m : Measure E) [IsFiniteMeasure p] [IsFiniteMeasure m]
    (h : p.restrict ({0}ᶜ : Set E) = m.restrict ({0}ᶜ : Set E)) :
    ∀ x, charFun p x - charFun m x = charFun p 0 - charFun m 0 := by
  intro x
  have split (μ : Measure E) [IsFiniteMeasure μ] (v : E) :
      charFun μ v = charFun (μ.restrict ({0}ᶜ : Set E)) v + μ.real {0} := by
    have e := charFun_add (μ.restrict ({0}ᶜ : Set E)) (μ.restrict ({0} : Set E)) v
    rw [Measure.restrict_compl_add_restrict (measurableSet_singleton 0)] at e
    have e0 : charFun (μ.restrict ({0} : Set E)) v = (μ.real {0} : ℂ) := by
      rw [charFun_apply, integral_singleton]
      simp
    rwa [e0] at e
  rw [split p x,split m x,split p 0,split m 0,h]
  ring

/-- A complex spectral coefficient written using four finite positive
measures. The two components are Fourier transforms of real signed
measures, not the pointwise real and imaginary parts of the transform. -/
noncomputable def complexRead (p m q n : Measure E) (x : E) : ℂ :=
  (charFun p x - charFun m x) + I * (charFun q x - charFun n x)

/-- Equality of the complex transforms at x and -x identifies both
signed transforms separately. -/
theorem separate_signed (p m q n a b c d : Measure E)
    (h : ∀ x, complexRead p m q n x = complexRead a b c d x) :
    (∀ x, charFun p x - charFun m x = charFun a x - charFun b x) ∧
    (∀ x, charFun q x - charFun n x = charFun c x - charFun d x) := by
  have hreal : ∀ x, charFun p x - charFun m x = charFun a x - charFun b x := by
    intro x
    have h1 := h x
    have h2 := congrArg (conj : ℂ →+* ℂ) (h (-x))
    simp only [complexRead] at h1 h2
    simp only [charFun_neg,map_add,map_sub,map_mul,conj_I,conj_conj] at h2
    linear_combination (1/2 : ℂ) * h1 + (1/2 : ℂ) * h2
  refine ⟨hreal,?_⟩
  intro x
  have h1 := h x
  simp only [complexRead,hreal x] at h1
  exact mul_left_cancel₀ I_ne_zero (add_left_cancel h1)

/-- The forward/backward cone overlap is only zero: a complex
matrix coefficient represented on both supports is constant. The eight
positive measures are the Jordan parts of the two complex reads. -/
theorem opposing_support_constant (p m q n a b c d : Measure E)
    [IsFiniteMeasure p] [IsFiniteMeasure m] [IsFiniteMeasure q] [IsFiniteMeasure n]
    [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] [IsFiniteMeasure d]
    (C D : Set E) (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hp : p.restrict C = p) (hm : m.restrict C = m)
    (hq : q.restrict C = q) (hn : n.restrict C = n)
    (ha : a.restrict D = a) (hb : b.restrict D = b)
    (hc : c.restrict D = c) (hd : d.restrict D = d)
    (hCD : C ∩ D ⊆ {0})
    (h : ∀ x, complexRead p m q n x = complexRead a b c d x) :
    ∀ x, complexRead p m q n x = complexRead p m q n 0 := by
  have hs := separate_signed p m q n a b c d h
  have hpm := off_origin_cancel p m a b C D hC hD hp hm ha hb hCD
    (cross_sum p m a b hs.1)
  have hqn := off_origin_cancel q n c d C D hC hD hq hn hc hd hCD
    (cross_sum q n c d hs.2)
  intro x
  simp only [complexRead,signed_constant p m hpm x,signed_constant q n hqn x]

end DotD12Cone
#print axioms DotD12Cone.charFun_add
#print axioms DotD12Cone.cross_sum
#print axioms DotD12Cone.off_origin_cancel
#print axioms DotD12Cone.signed_constant
#print axioms DotD12Cone.separate_signed
#print axioms DotD12Cone.opposing_support_constant

namespace DotD12Cone
variable {E H W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Fourier-support result plugs into the actual dense word
orbit used by Sectors 2(c), without assuming constant coefficients. -/
theorem invariant_from_spectral_reads (eval : W → H) (hdense : DenseRange eval)
    (U : E → H →L[ℂ] H) (v : H) (hU : U 0 = 1)
    (C D : Set E) (hC : MeasurableSet C) (hD : MeasurableSet D) (hCD : C ∩ D ⊆ {0})
    (p m q n a b c d : W → Measure E)
    (fp : ∀ w, IsFiniteMeasure (p w)) (fm : ∀ w, IsFiniteMeasure (m w))
    (fq : ∀ w, IsFiniteMeasure (q w)) (fn : ∀ w, IsFiniteMeasure (n w))
    (fa : ∀ w, IsFiniteMeasure (a w)) (fb : ∀ w, IsFiniteMeasure (b w))
    (fc : ∀ w, IsFiniteMeasure (c w)) (fd : ∀ w, IsFiniteMeasure (d w))
    (hp : ∀ w, (p w).restrict C = p w) (hm : ∀ w, (m w).restrict C = m w)
    (hq : ∀ w, (q w).restrict C = q w) (hn : ∀ w, (n w).restrict C = n w)
    (ha : ∀ w, (a w).restrict D = a w) (hb : ∀ w, (b w).restrict D = b w)
    (hc : ∀ w, (c w).restrict D = c w) (hd : ∀ w, (d w).restrict D = d w)
    (hforward : ∀ x w, ⟪v,U x (eval w)⟫_ℂ = complexRead (p w) (m w) (q w) (n w) x)
    (hbackward : ∀ x w, ⟪v,U x (eval w)⟫_ℂ = complexRead (a w) (b w) (c w) (d w) x) :
    ∀ x, (U x).adjoint v = v := by
  apply DotD12Weak.invariant_from_constant_coefficient eval hdense U v
  intro x w
  letI := fp w
  letI := fm w
  letI := fq w
  letI := fn w
  letI := fa w
  letI := fb w
  letI := fc w
  letI := fd w
  have he : ∀ t, complexRead (p w) (m w) (q w) (n w) t =
      complexRead (a w) (b w) (c w) (d w) t := fun t => (hforward t w).symm.trans (hbackward t w)
  have hh := opposing_support_constant (p w) (m w) (q w) (n w) (a w) (b w) (c w) (d w)
    C D hC hD (hp w) (hm w) (hq w) (hn w) (ha w) (hb w) (hc w) (hd w) hCD he x
  rw [hforward,hh,← hforward 0 w,hU]
  rfl

end DotD12Cone
#print axioms DotD12Cone.invariant_from_spectral_reads
