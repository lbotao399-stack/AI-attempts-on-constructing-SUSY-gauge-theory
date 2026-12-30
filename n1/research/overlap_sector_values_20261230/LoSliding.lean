import LoWindow
import LoWeakClaim
import LoTestDerivative
import LoPrimitive

/-!
# Integrate the weak rotation identity before taking a boost derivative
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm
namespace LorentzFirst
variable {T : Theory} {G : ℝ → T.H} {δ x b : ℝ}

theorem integrated (c : Continuous G) (hx : |x| < δ/2) (hb : b ∈ Ioo 0 (δ/2))
    (v w : T.H)
    (r : ∀ t : ℝ, |t| < δ → HasDerivAt (fun s => ⟪v,G s⟫_ℂ) (-Complex.I * ⟪w,G t⟫_ℂ) t) :
    ⟪w,segment T G b x⟫_ℂ = ⟪v,Complex.I • (G (x+b) - G x)⟫_ℂ := by
  have f : Continuous (fun t => -Complex.I * ⟪w,G t⟫_ℂ) := by fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t k => r t (in_range hx hb t k)) (f.intervalIntegrable x (x+b))
  rw [intervalIntegral.integral_const_mul,segment_read c] at e
  rw [inner_smul_right,inner_sub_right,← e,← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]

theorem sliding (c : Continuous G) (p : Pairings T G δ) (hx : |x| < δ/2)
    (hb : b ∈ Ioo 0 (δ/2)) : Tangent T (segment T G b) x := by
  obtain ⟨S,d,r⟩ := p
  let q := Complex.I • (G (x+b) - G x)
  let g := fun y : ℝ => T.U.lor (boost (-y)) q
  have cg : Continuous g := (T.U.lor_continuous q).comp (boost_cont.comp continuous_neg)
  refine ⟨_,segment_deriv c b x,?_⟩
  have e : g 0 = q := by simp [g,boost_zero]
  change HasDerivAt _ q 0
  rw [← e]
  apply differentiate (T := T) cg d
  intro v j y
  obtain ⟨w,u,k⟩ := r v j
  have a := test_derivative u (segment T G b x) y
  rw [integrated c hx hb _ _ (k y),move_inner] at a
  exact a

#print axioms LorentzFirst.integrated
#print axioms LorentzFirst.sliding
end LorentzFirst
