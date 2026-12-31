import ChargeLimit.Quadrature
import ChargeLimit.UnitTile

/-! An explicit translation average on the whole of spacetime.
This average does not assume mixing or a unique invariant vector. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace ChargeLimit.Spectral.Rep
open Physical Ordered

def wide (n : ℕ) (a : X) := (node n)⁻¹ • a

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (R : Rep H)

def widen (n : ℕ) : Rep H where
  U a := R.U (wide n a)
  zero v := by simp only [wide,smul_zero,R.zero]
  add a b v := by rw [wide,smul_add,R.add]; rfl
  cont v := (R.cont v).comp (by unfold wide; fun_prop)

def average (f : Test) (n : ℕ) : H →L[ℂ] H := (R.widen n).smear f

lemma average_bound (f : Test) (n : ℕ) : ‖R.average f n‖ ≤ ‖f.toLp 1 volume‖ :=
  (R.widen n).smear_bound f

lemma average_eq (f : Test) (n : ℕ) (v : H) :
    R.average f n v = ∫ x, f x • R.U (wide n x) v := rfl

lemma average_shift (f : Test) (a : X) (n : ℕ) (v : H) :
    R.average f n (R.U a v) = R.average (shiftBy (node n • a) f) n v := by
  rw [average_eq,average_eq,← integral_add_right_eq_self
    (fun x => shiftBy (node n • a) f x • R.U (wide n x) v) (node n • a)]
  simp only [shiftBy_apply,add_sub_cancel_right,wide,smul_add,inv_smul_smul₀ (node_pos n).ne',R.add]

variable [CompleteSpace H]

lemma average_difference (f : Test) (a : X) (v : H) :
    Tendsto (fun n => R.average f n (R.U a v - v)) atTop (𝓝 0) := by
  let g (n : ℕ) := shiftBy (node n • a) f - f
  have hg : Tendsto g atTop (𝓝 0) := by
    have ht := ((node_tendsto.mono_right nhdsWithin_le_nhds).smul_const a)
    rw [zero_smul] at ht
    have hf : shiftBy 0 f = f := by ext x; simp
    have he := ((shift_continuous f).tendsto _).comp ht
    rw [hf] at he
    have hb := he.sub_const f
    rw [sub_self] at hb
    exact hb
  have hn : Tendsto (fun n => ‖(g n).toLp 1 volume‖ * ‖v‖) atTop (𝓝 0) := by
    have ht := (((SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure X)).continuous.tendsto _).comp hg)
    rw [map_zero] at ht
    simpa using ht.norm.mul_const ‖v‖
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hn
  have he : R.average f n (R.U a v - v) = R.average (g n) n v := by
    rw [map_sub,average_shift]
    exact (congrArg (fun A : (R.widen n).algebra => A.val v)
      (map_sub (R.widen n).A (shiftBy (node n • a) f) f)).symm
  rw [he]
  exact ((R.average (g n) n).le_of_opNorm_le (R.average_bound (g n) n) v)

lemma average_fixed {f : Test} (hf : (∫ x, f x) = 1) (n : ℕ) {v : H}
    (hv : ∀ x, R.U x v = v) : R.average f n v = v := by
  simp_rw [average_eq,hv,integral_smul_const,hf,one_smul]

end ChargeLimit.Spectral.Rep
