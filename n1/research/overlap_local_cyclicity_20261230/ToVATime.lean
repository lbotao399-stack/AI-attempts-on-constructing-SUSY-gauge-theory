import ToVAClaim
import FdSharpIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Localize in time, then use separation by compact smooth functions. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory GoT.Point ChiralValues InsertionEstimate FieldReconstruction
namespace SharpCyclic

theorem time_test (f : Test) (hf : HasCompactSupport f) (χ : ℝ → ℝ) (d : ContDiff ℝ ∞ χ) :
    ∃ g : Test, HasCompactSupport g ∧ ∀ x : E4, g x = (χ (x 0) : ℂ) * f x := by
  let m := fun x : E4 => (χ (x 0) : ℂ)
  have c : HasCompactSupport (fun x => m x * f x) := hf.mul_left (f := m)
  have s : ContDiff ℝ ∞ m := Complex.ofRealCLM.contDiff.comp
    (d.comp (EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ).contDiff)
  exact ⟨c.toSchwartzMap (s.mul f.smooth'),c,fun _ => rfl⟩

theorem time_slice {T : Theory} {A : MatrixForm T} (q : TraceZero A)
    (Z : T.L) (f g : Test) (v w : T.U.smooth) (χ : ℝ → ℝ)
    (e : ∀ x : E4, g x = (χ (x 0) : ℂ) * f x) (t : ℝ) :
    realSlice A Z g v w t = χ t • realSlice A Z f v w t := by
  have i : A Z (tr (-clock t) g) = A Z ((χ t : ℂ) • tr (-clock t) f) := by
    apply q
    intro x hx
    simp only [tr,SchwartzMap.compSubConstCLM_apply,SchwartzMap.smul_apply,smul_eq_mul,
      e,sub_neg_eq_add,PiLp.add_apply,hx,zero_add,clock_component]
  rw [realSlice,realSlice,i,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,Complex.coe_smul]

theorem separate (p : ℝ → ℂ) (a : Integrable p) (c : Continuous p)
    (h : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∫ t, χ t • p t = 0) :
    p 0 = 0 := by
  have k : p =ᵐ[volume] (fun _ => (0 : ℂ)) :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero a.locallyIntegrable h
  exact congrFun (Measure.eq_of_ae_eq k c continuous_const) 0

#print axioms SharpCyclic.time_test
#print axioms SharpCyclic.time_slice
#print axioms SharpCyclic.separate
end SharpCyclic
