import ChargeLimit.DiskJetPhysical

/-! Second coefficients on a real line, with derivatives in the full ambient norm. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : ℝ → E} {a b c d e k : E}

structure Jet (f : ℝ → E) (a b c : E) : Prop where
  smooth : ContDiffAt ℝ 2 f 0
  value : f 0 = a
  first : deriv f 0 = b
  second : deriv (deriv f) 0 = (2:ℝ) • c

def quad (f : ℝ → E) := (1/2:ℝ) • deriv (deriv f) 0

lemma jet (h : ContDiffAt ℝ 2 f 0) :
    Jet f (f 0) (deriv f 0) (quad f) := by
  refine ⟨h,rfl,rfl,?_⟩
  simp [quad,smul_smul]

namespace Jet

lemma near (h : Jet f a b c) : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (deriv f t) t := by
  filter_upwards [h.smooth.eventually (by norm_num)] with t ht
  exact (ht.differentiableAt (by norm_num)).hasDerivAt

lemma has (h : Jet f a b c) : HasDerivAt f b 0 := h.first ▸ h.near.self_of_nhds

lemma twice (h : Jet f a b c) : HasDerivAt (deriv f) ((2:ℝ) • c) 0 := by
  have hd : ContDiffAt ℝ 1 (deriv f) 0 :=
    (h.smooth.fderiv_right (m:=1) le_rfl).clm_apply (contDiffAt_const (c:=(1:ℝ)))
  rw [← h.second]
  exact (hd.differentiableAt one_ne_zero).hasDerivAt

lemma unique (h : Jet f a b c) (j : Jet f d e k) : a = d ∧ b = e ∧ c = k := by
  refine ⟨h.value.symm.trans j.value,h.first.symm.trans j.first,?_⟩
  exact smul_right_injective E (by norm_num : (2:ℝ) ≠ 0) (h.second.symm.trans j.second)

end Jet

end ChargeLimit.Screening
