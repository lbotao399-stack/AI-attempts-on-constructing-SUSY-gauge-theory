import ChargeLimit.Ray
import ChargeLimit.PacketSeparate

/-! A single fixed array of field labels is enough. The uniqueness
argument can be applied at a selected order with no information on
other orders. -/
noncomputable section
open Paper Complex MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Ordered
open Physical
variable {D E : Data} {k : ℕ} (r : Regular D) (s : Regular E) {a : Fin k → Paper.Field}

include r s in
theorem along_unique (h : ∀ f, values D a f = values E a f)
    (f : Fin k → Test) (hc : ∀ j, HasCompactSupport (⇑(f j))) {z : ℂ} (hz : z ∈ Glue.upper) :
    D.along a f z = E.along a f z := by
  apply sub_eq_zero.mp
  refine Glue.boundary_zero ((r.along_diff a f hc).sub (s.along_diff a f hc)) ?_ hz
  intro w hw
  have ht := (r.along_tendsto a f w hw).sub (s.along_tendsto a f w hw)
  rw [h,sub_self] at ht
  exact ht

include r in
lemma Regular.shift_continuous (a : Fin k → Paper.Field) {ε : ℝ} (he : 0 < ε) :
    Continuous fun x => D.extension a (shifted ε x) := by
  refine (r.provides a).1.continuousOn.comp_continuous ?_ (shifted_inside he)
  unfold shifted
  exact continuous_pi fun j => continuous_pi fun μ =>
    (continuous_ofReal.comp ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) μ).comp
      (continuous_apply j))).sub continuous_const

include r s in
theorem shift_unique (h : ∀ f, values D a f = values E a f)
    {ε : ℝ} (he : 0 < ε) (x : Points k) :
    D.extension a (shifted ε x) = E.extension a (shifted ε x) := by
  apply sub_eq_zero.mp
  refine packet_separate ((r.shift_continuous a he).sub (s.shift_continuous a he)) ?_ x
  intro g hg
  have hz : (ε:ℂ) * I ∈ Glue.upper := by simpa [Glue.upper] using he
  have hh := along_unique r s h g hg hz
  simp only [Data.along,ray,mul_I_re,ofReal_im,neg_zero,zero_smul,sub_zero,
    mul_I_im,ofReal_re] at hh
  simp only [Pi.sub_apply,mul_sub,packet]
  rw [integral_sub ((r.boundary a g).1 ε he) ((s.boundary a g).1 ε he)]
  exact sub_eq_zero.mpr hh

end ChargeLimit.Ordered
