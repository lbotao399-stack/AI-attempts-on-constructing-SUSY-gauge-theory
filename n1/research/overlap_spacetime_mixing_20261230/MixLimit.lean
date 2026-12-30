import MixAction
import MixChain

/-!
# Passing to the first-order displacement on an escaping ray
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT
namespace SpacetimeMixing

variable {ι : Type} {F : Filter ι}

theorem scaled_action (j : Fin 3) (s u : ℝ) (x : E4) :
    lorentz (boost j (s*u/2)) x - x =
      (s * root (s*u/2)) • mix j (u • x) + (s^2*u/2) • plane j (u • x) := by
  rw [boost_action,mix_smul,plane_smul,smul_smul,smul_smul]
  congr 2 <;> ring

theorem scaled_limit {u : ι → ℝ} {X : ι → E4} {x : E4}
    (a : Tendsto u F (𝓝 0)) (b : Tendsto (fun i => u i • X i) F (𝓝 x))
    (j : Fin 3) (s : ℝ) :
    Tendsto (fun i => lorentz (boost j (s*u i/2)) (X i) - X i) F
      (𝓝 (s • mix j x)) := by
  have r : Tendsto (fun i => root (s*u i/2)) F (𝓝 1) := by
    have h : Continuous (fun t => root (s*t/2)) := by unfold root; fun_prop
    simpa [root] using (h.continuousAt.tendsto.comp a)
  have l := ((r.const_mul s).smul ((mix_cont j).continuousAt.tendsto.comp b)).add
    (((a.const_mul (s^2)).div_const 2).smul ((plane_cont j).continuousAt.tendsto.comp b))
  simpa only [scaled_action,Function.comp_def,mul_one,mul_zero,zero_div,zero_smul,add_zero]
    using l

#print axioms SpacetimeMixing.scaled_action
#print axioms SpacetimeMixing.scaled_limit
end SpacetimeMixing
