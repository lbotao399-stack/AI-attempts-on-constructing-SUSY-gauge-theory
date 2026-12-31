import ChargeLimit.ShearDescent
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! Control along one real spin direction suffices. Pointwise
differentiability on the entire fixed subspace implies uniform
boundedness of the difference quotients. Conjugation by a sequence
of boosts then forces the action to be trivial. -/
noncomputable section
open Paper Filter Metric
open scoped Topology
namespace ChargeLimit.Vacua
open Physical Ordered GNS Physical.Frames
variable {T : QuantumTheory} (W : SectorBase T)

def shearPath (x : Fixed W) (t : ℝ) := T.poincare 0 (Pauli.shear t) x

def RegularShear : Prop := ∀ x : Fixed W, DifferentiableAt ℝ (shearPath W x) 0

def shearChange (t : ℝ) : Fixed W →L[ℂ] T.H :=
  ((T.poincare 0 (Pauli.shear t)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Fixed W).subtypeL) - (Fixed W).subtypeL

lemma shearChange_apply (t : ℝ) (x : Fixed W) :
    shearChange W t x = shearPath W x t - (x:T.H) := rfl

lemma shear_conjugate (t : ℝ) (ht : 0 < t) (x : Fixed W) :
    ∃ y : Fixed W, ‖y‖ = ‖x‖ ∧ ‖shearChange W 1 x‖ = ‖shearChange W (t^2) y‖ := by
  let B := boost t (by exact_mod_cast ht.ne')
  let y : Fixed W := ⟨_,spin_fixed W B x⟩
  refine ⟨y,(T.poincare 0 B).norm_map x,?_⟩
  rw [shearChange_apply,shearChange_apply,← (T.poincare 0 B).norm_map,map_sub]
  unfold shearPath
  rw [← spin_mul W,Complex.ofReal_one,contract_shear,mul_one,spin_mul W,Complex.ofReal_pow]

theorem regular_bound (h : RegularShear W) :
    ∃ C : ℝ, ∀ n, ‖((node n)^2)⁻¹ • shearChange W ((node n)^2)‖ ≤ C := by
  let t (n : ℕ) := (node n)^2
  have ht : Tendsto t atTop (𝓝[≠] 0) := by
    have ha := (node_tendsto.mono_right nhdsWithin_le_nhds).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at ha
    exact tendsto_nhdsWithin_iff.mpr
      ⟨ha,Eventually.of_forall fun n => (pow_pos (node_pos n) 2).ne'⟩
  apply banach_steinhaus (g:=fun n => (t n)⁻¹ • shearChange W (t n))
  intro x
  have he : shearPath W x 0 = (x:T.H) := by
    rw [shearPath,Complex.ofReal_zero,shear_zero,W.poincare_one]
    rfl
  have hh := (hasDerivAt_iff_tendsto_slope.mp (h x).hasDerivAt).comp ht
  simp only [Function.comp_def,slope_def_module,sub_zero,he] at hh
  obtain ⟨C,hC⟩ := (isBounded_range_of_tendsto _ hh).exists_norm_le
  exact ⟨C,fun n => hC _ (Set.mem_range_self n)⟩

theorem regular_iff : RegularShear W ↔ Scalars W := by
  constructor
  · intro h
    obtain ⟨C,hC⟩ := regular_bound W h
    have hx (x : Fixed W) : T.poincare 0 (Pauli.shear 1) x = x := by
      suffices hz : ‖shearChange W 1 x‖ ≤ 0 by
        rw [shearChange_apply,shearPath,Complex.ofReal_one] at hz
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)
      have ht := (((node_tendsto.mono_right nhdsWithin_le_nhds).pow 2).mul_const C).mul_const ‖x‖
      rw [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_mul] at ht
      refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
      obtain ⟨y,hy,hq⟩ := shear_conjugate W _ (node_pos n) x
      let G := ((node n)^2)⁻¹ • shearChange W ((node n)^2)
      have hg := (G.le_opNorm y).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
      rw [show G y = ((node n)^2)⁻¹ • shearChange W ((node n)^2) y from rfl,
        norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos (node_pos n) 2)),
        inv_mul_le_iff₀ (pow_pos (node_pos n) 2),hy,← mul_assoc] at hg
      exact hq.trans_le hg
    exact (scalars_iff W).mpr (test_of_fixed W hx)
  intro h x
  have he : shearPath W x = fun _ => (x:T.H) := funext fun _ => h _ _ _
  rw [he]
  exact differentiableAt_const _

end ChargeLimit.Vacua
