import ChargeLimit.ForceOrbit

/-! Exact sinusoid of a rotated fine plaquette and the curvature gain
in its first derivative. The cyclic permutation need not fix a basepoint. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

def wave (z d t : ℝ) := Real.cos t * z + Real.sin t * d
def speed (z d t : ℝ) := -Real.sin t * z + Real.cos t * d

lemma arc_tr (a : Fin 3) (g : SU2) (t : ℝ) :
    tr (arc a t * g) = wave (tr g) (component a g) t := by
  change (trace ((arc a t).val * g.val)).re = _
  simp only [arc,add_mul,smul_mul_assoc,one_mul,trace_add,trace_smul,smul_eq_mul]
  simp only [tr,component,wave,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.mul_im,smul_mul_assoc,trace_smul,
    smul_eq_mul]
  ring

lemma cycle (a : Fin 3) (L R : SU2) (b : Bool) (t : ℝ) :
    tr (L * spin b a t * R) =
      wave (tr (R*L)) (if b then -component a (R*L) else component a (R*L)) t := by
  rw [mul_assoc,tr_cycle (L) _,mul_assoc,displacement,arc_tr]
  cases b <;> simp [wave]

theorem sine {f : ℝ → SU2} (h : Orbit a f) :
    ∃ d : ℝ, |d| ≤ 2 * chord (f 0) ∧ ∀ t, tr (f t) = wave (tr (f 0)) d t := by
  obtain ⟨L,R,b,h⟩ := h
  have k : f 0 = L * R := by rw [h,initial,mul_one]
  refine ⟨if b then -component a (R*L) else component a (R*L),?_,fun t => ?_⟩
  · rw [k,chord_cycle]
    cases b <;> simpa only [Bool.false_eq_true,↓reduceIte,abs_neg] using component_bound a (R*L)
  rw [h t,k,tr_cycle L R,cycle]

lemma wave_deriv (z d t : ℝ) : HasDerivAt (wave z d) (speed z d t) t :=
  ((Real.hasDerivAt_cos t).mul_const z).fun_add ((Real.hasDerivAt_sin t).mul_const d)

lemma speed_deriv (z d t : ℝ) : HasDerivAt (speed z d) (-wave z d t) t := by
  apply (((Real.hasDerivAt_sin t).neg.mul_const z).fun_add
    ((Real.hasDerivAt_cos t).mul_const d)).congr_deriv
  unfold wave
  ring

lemma speed_eq (z d t : ℝ) : speed z d t = wave z d (t + Real.pi/2) := by
  simp [speed,wave,Real.cos_add,Real.sin_add]

end ChargeLimit.Force
