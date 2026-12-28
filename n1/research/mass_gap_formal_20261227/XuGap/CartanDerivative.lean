import XuGap.PrimitiveMiddle

/-!
# The undotted infinitesimal rotation cancels differentiated dotted entries
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

/-- The complex-linear part of the infinitesimal diagonal action. -/
def leftDerivative (h : ℂ → ℂ) : ℂ :=
  (deriv (fun r : ℝ => h r) 0 - Complex.I * deriv (fun r : ℝ => h (Complex.I * r)) 0) / 2

theorem restricted_exp_derivative {f : ℂ → ℂ} (h : DifferentiableAt ℂ f 0) (a c : ℂ) :
    HasDerivAt (fun r : ℝ => Complex.exp (a * (c*r)) * f (conj (c*r)))
      (a*c*f 0 + deriv f 0 * conj c) 0 := by
  have e : HasDerivAt (fun r : ℝ => (r:ℂ)) 1 0 := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using
      (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ)))
  have k : HasDerivAt f (deriv f 0) (conj c * ((0:ℝ):ℂ)) := by
    rw [Complex.ofReal_zero,mul_zero]
    exact h.hasDerivAt
  have m := ((e.const_mul c).const_mul a).cexp.mul (k.comp (h := fun r : ℝ => conj c * (r:ℂ)) 0 (e.const_mul (conj c)))
  simpa [Function.comp_def] using m

theorem leftDerivative_weight {f : ℂ → ℂ} (h : DifferentiableAt ℂ f 0) (a : ℂ) :
    leftDerivative (fun z => Complex.exp (a*z) * f (conj z)) = a * f 0 := by
  have e := (restricted_exp_derivative h a 1).deriv
  simp only [one_mul,mul_one,map_one] at e
  rw [leftDerivative,e,(restricted_exp_derivative h a Complex.I).deriv,Complex.conj_I]
  have k := Complex.I_mul_I
  linear_combination -(a * f 0 - deriv f 0) / 2 * k

def LeftWeight (h : ℂ → ℂ) (a : ℂ) : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableAt ℂ f 0 ∧ ∀ z, h z = Complex.exp (a*z) * f (conj z)

theorem LeftWeight.read {h : ℂ → ℂ} {a : ℂ} (w : LeftWeight h a) :
    leftDerivative h = a * h 0 := by
  obtain ⟨f,p,q⟩ := w
  rw [funext q,leftDerivative_weight p]
  simp

theorem LeftWeight.add {f g : ℂ → ℂ} {a : ℂ} (h : LeftWeight f a) (k : LeftWeight g a) :
    LeftWeight (fun z => f z + g z) a := by
  obtain ⟨u,r,e⟩ := h
  obtain ⟨v,s,d⟩ := k
  refine ⟨fun z => u z + v z,r.add s,fun z => ?_⟩
  simp only [e,d,mul_add]

theorem LeftWeight.sum {ι : Type} (s : Finset ι) (g : ι → ℂ → ℂ) (a : ℂ)
    (h : ∀ i, LeftWeight (g i) a) : LeftWeight (fun z => ∑ i ∈ s, g i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,differentiableAt_const _,by simp⟩
  | @insert i s he ih => simpa only [Finset.sum_insert he] using (h i).add ih

#print axioms XuGap.restricted_exp_derivative
#print axioms XuGap.leftDerivative_weight
#print axioms XuGap.LeftWeight.read
#print axioms XuGap.LeftWeight.add
#print axioms XuGap.LeftWeight.sum

end XuGap
