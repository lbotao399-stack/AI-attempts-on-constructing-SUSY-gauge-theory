import ChargeLimit.FlowRay

/-! The reverse implication only needs vertical strong limits.
No separate spectral data are assumed for the holomorphic flow. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : Rep E} {φ : R.Character} {p : Fin 4 → ℝ} {z : Four}

variable {K L : Flow E} {t : ℝ}

open Tubes

namespace Realizes
variable (h : Realizes R K)
include h

theorem allowed (ht : 0 < t) (hl : Live φ) (hn : φ (h.heat ht) ≠ 0) :
    cone hl.choose := by
  obtain ⟨g,hg,_⟩ := exists_extension_norm_eq R.algebra.toSubalgebra.toSubmodule φ.val
  refine cone_of_dual fun y hy =>
    bounded_amplitude (norm_nonneg g) (norm_pos_iff.mpr hn) fun u hu => ?_
  have hz := ray_mem ht hy hu
  have hb := (g.le_opNorm (K.act _)).trans
    (mul_le_mul_of_nonneg_left (K.contract _ hz) (norm_nonneg g))
  rw [mul_one,h.ray ht hl.wave g hg hz,norm_mul,norm_exp] at hb
  simpa only [Complex.mul_re,Complex.mul_im,I_im,I_re,ofReal_re,ofReal_im,zero_mul,
    mul_zero,one_mul,mul_one,zero_add,add_zero,sub_zero,zero_sub,neg_mul] using hb

lemma kill (ht : 0 < t) {f : Test}
    (hf : ∀ p : Fin 4 → ℝ, cone p → (∫ x : X, exp (I * lorentzForm p x) * f x) = 0) :
    h.heat ht * R.A f = 0 := by
  apply R.characters_separate
  intro φ
  rw [map_mul,mul_eq_zero]
  by_cases hn : φ (h.heat ht) = 0
  · exact .inl hn
  right
  by_contra he
  have hl := live_of_smear he
  obtain ⟨g,hg,hg'⟩ := hl.choose_spec.2
  exact he ((R.symbol hl.wave hg hg' f).trans (hf _ (h.allowed ht hl hn)))

theorem forward : Forward R := by
  intro f hf v
  rw [← R.A_apply]
  refine tendsto_nhds_unique_of_eventuallyEq (h.recovery _) tendsto_const_nhds ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  exact congrArg (fun a : R.algebra => a.val v) (h.kill ht hf)

end Realizes

theorem forward_iff (R : Rep E) : Forward R ↔ ∃ K, Realizes R K :=
  ⟨fun h => ⟨_,h.realizes⟩,fun ⟨_,h⟩ => h.forward⟩

theorem core_iff {D : Submodule ℂ E} (C : R.Core D) :
    (∀ u, C.Nonnegative (spin u)) ↔ ∃ K, Realizes R K :=
  C.cone_iff.symm.trans (forward_iff R)

end ChargeLimit.Heat
