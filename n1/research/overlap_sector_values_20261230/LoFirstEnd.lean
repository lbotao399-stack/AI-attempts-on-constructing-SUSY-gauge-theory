import LoReal
import LoSliding
import LoAverage

/-!
# A continuous real orbit and scalar test derivatives supply the analytic germ
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm
namespace LorentzFirst
variable {T : Theory} {G : ℝ → T.H} {δ : ℝ}

theorem holomorphic (c : Continuous G) (p : 0 < δ) (h : Pairings T G δ) :
    DifferentiableOn ℂ (continuation T G) (Metric.ball 0 (δ/2)) := by
  apply (uniform (T := T) p c).tendstoLocallyUniformlyOn.differentiableOn _ Metric.isOpen_ball
  filter_upwards [Ioo_mem_nhdsGT (half_pos p)] with b hb
  have d : DifferentiableOn ℂ (continuation T (segment T G b)) (Metric.ball 0 (δ/2)) := by
    intro z hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    exact (derivative (sliding c h ((Complex.abs_re_le_norm z).trans_lt hz) hb)).differentiableWithinAt
  exact d.const_smul ((b⁻¹:ℝ):ℂ)

theorem weak_extension : WeakExtension := by
  intro T K F h
  refine ⟨h.1,fun a => ?_⟩
  obtain ⟨δ,p,G,e,c,r,u⟩ := h.2 a
  refine ⟨δ/2,half_pos p,continuation T G,holomorphic c p r,?_⟩
  intro t k
  rw [real_axis,imaginary_axis,e]
  exact ⟨u t (by linarith),rfl⟩

theorem weak_group : WeakGroup := by
  intro T K ι v F h d r
  exact LorentzGerm.group (v := v) (F := F) h ⟨d,fun i => ⟨(r i).1,weak_extension (r i).2⟩⟩

#print axioms LorentzFirst.holomorphic
#print axioms LorentzFirst.weak_extension
#print axioms LorentzFirst.weak_group
end LorentzFirst
