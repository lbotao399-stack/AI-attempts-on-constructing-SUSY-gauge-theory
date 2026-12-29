import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic

/-! The literal measured real coefficient of varying finite original
marked-word cutoffs determines an allowed complex error. No fixed
finite list or complex coefficient convergence is required. -/
noncomputable section
open Filter Topology
namespace XuGap

theorem originalMarkedRealLimitBound944 (A r e b : ℝ) (x : ℂ) (q : ℕ → ℂ)
    (hA:0 ≤ A) (h:∀ j, ‖q j-(r:ℂ)*x‖ ≤ r*e)
    (lim:Tendsto (fun j=>A*(q j).re) atTop (𝓝 b)):
    |b-A*r*x.re| ≤ A*r*e := by
  have hRe (j:ℕ): |(q j).re-r*x.re|≤r*e:=by
    have hj:=Complex.abs_re_le_norm (q j-(r:ℂ)*x)
    rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hj
    exact hj.trans (h j)
  refine le_of_tendsto ((lim.sub_const (A*r*x.re)).abs) (Eventually.of_forall fun j=>?_)
  rw [show A*(q j).re-A*r*x.re=A*((q j).re-r*x.re) by ring,abs_mul,abs_of_nonneg hA,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hRe j) hA

theorem originalMarkedRealLimitError944 (A r e b : ℝ) (x : ℂ) (q : ℕ → ℂ)
    (hA:0 < A) (hr:0 ≤ r) (he:0≤e)
    (h:∀ j, ‖q j-(r:ℂ)*x‖ ≤ r*e)
    (lim:Tendsto (fun j=>A*(q j).re) atTop (𝓝 b)):
    ∃ err : ℂ, ‖err‖ ≤ e ∧ b=A*((r:ℂ)*(x+err)).re := by
  have hb:=originalMarkedRealLimitBound944 A r e b x q hA.le h lim
  by_cases hz:r=0
  · have hB:b=0:=by
      have hb' : |b|≤0:=by simpa [hz] using hb
      exact abs_eq_zero.mp (le_antisymm hb' (abs_nonneg _))
    exact ⟨0,by simpa using he,by simp [hB,hz]⟩
  have hrpos:0<r:=lt_of_le_of_ne hr (Ne.symm hz)
  let v:ℝ:=(b-A*r*x.re)/(A*r)
  refine ⟨(v:ℂ),?_,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs]
    dsimp [v]
    rw [abs_div,abs_of_nonneg (mul_nonneg hA.le hr)]
    exact (div_le_iff₀ (mul_pos hA hrpos)).mpr (by linarith only [hb,show e*(A*r)=A*r*e by ring])
  · rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re,Complex.ofReal_re]
    dsimp [v]
    field_simp
    ring

#print axioms originalMarkedRealLimitBound944
#print axioms originalMarkedRealLimitError944
end XuGap
