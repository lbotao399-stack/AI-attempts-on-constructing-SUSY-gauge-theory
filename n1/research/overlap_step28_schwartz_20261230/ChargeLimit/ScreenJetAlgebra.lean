import ChargeLimit.ScreenJet

/-! Extensionality, linearity and noncommutative multiplication of second coefficients. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

namespace Jet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : ℝ → E} {a b c d e k : E}

lemma congr (h : Jet f a b c) (he : f =ᶠ[𝓝 0] g) : Jet g a b c :=
  ⟨h.smooth.congr_of_eventuallyEq he.symm,he.self_of_nhds.symm.trans h.value,
    he.deriv_eq.symm.trans h.first,he.deriv.deriv_eq.symm.trans h.second⟩

lemma const (a : E) : Jet (fun _ => a) a 0 0 := by
  exact ⟨contDiffAt_const,rfl,by simp,by simp⟩

lemma add (h : Jet f a b c) (j : Jet g d e k) :
    Jet (fun t => f t + g t) (a + d) (b + e) (c + k) := by
  refine ⟨h.smooth.add j.smooth,congrArg₂ (· + ·) h.value j.value,(h.has.fun_add j.has).deriv,?_⟩
  have he : deriv (fun t => f t + g t) =ᶠ[𝓝 0] (fun t => deriv f t + deriv g t) := by
    filter_upwards [h.near,j.near] with t ht jt
    exact (ht.fun_add jt).deriv
  rw [he.deriv_eq,(h.twice.fun_add j.twice).deriv,smul_add]

lemma map {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Jet f a b c) (L : E →L[ℝ] F) :
    Jet (fun t => L (f t)) (L a) (L b) (L c) := by
  refine ⟨L.contDiff.contDiffAt.comp 0 h.smooth,congrArg L h.value,
    (L.hasFDerivAt.comp_hasDerivAt 0 h.has).deriv,?_⟩
  have he : deriv (fun t => L (f t)) =ᶠ[𝓝 0] L ∘ deriv f := by
    filter_upwards [h.near] with t ht
    exact (L.hasFDerivAt.comp_hasDerivAt t ht).deriv
  rw [he.deriv_eq,(L.hasFDerivAt.comp_hasDerivAt 0 h.twice).deriv,map_smul]

lemma mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : ℝ → R} {a b c d e k : R}
    (h : Jet f a b c) (j : Jet g d e k) :
    Jet (fun t => f t * g t) (a * d) (b * d + a * e) (c * d + b * e + a * k) := by
  refine ⟨h.smooth.mul j.smooth,congrArg₂ (· * ·) h.value j.value,?_,?_⟩
  · simpa only [h.value,j.value] using (h.has.fun_mul j.has).deriv
  have he : deriv (fun t => f t * g t) =ᶠ[𝓝 0]
      (fun t => deriv f t * g t + f t * deriv g t) := by
    filter_upwards [h.near,j.near] with t ht jt
    exact (ht.fun_mul jt).deriv
  rw [he.deriv_eq,((h.twice.fun_mul j.has).fun_add (h.has.fun_mul j.twice)).deriv,
    h.value,j.value,h.first,j.first,smul_mul_assoc,mul_smul_comm]
  module

end Jet

end ChargeLimit.Screening
