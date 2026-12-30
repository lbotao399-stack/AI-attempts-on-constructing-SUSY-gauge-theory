import XuGap.SeaHistory
import XuGap.SeaReadout

/-!
# Reading a moving spectral packet on the joint history

Only the link map is needed to recover the whole projectors. The
other arguments, including the test of the level, can use every
auxiliary coordinate.
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory TopologicalSpace XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] {Ω : Type} [MeasurableSpace Ω]
    (D : History n Ω) (β : ℝ) {m : ℝ} (e : Even n) (hm : 0 < m)

def History.live := D.link ⁻¹' supportSet n β
def History.pull (z : D.live β) : supportSet n β := ⟨D.link z.val,z.property⟩
def History.grid (z : D.live β) := supportGrid β (D.pull β z)

theorem History.live_meas : MeasurableSet (D.live β) :=
  D.measurable (support_open β).measurableSet

theorem History.pull_meas : Measurable (D.pull β) :=
  (D.measurable.comp (measurable_subtype_coe (p := fun z => z ∈ D.live β))).subtype_mk
    (h := fun z => z.property)

theorem History.read_link {E : Type} [MeasurableSpace E] (f : Config n → E)
    (hf : Measurable (fun y : supportSet n β => f y.val)) :
    Measurable (fun z : D.live β => f (D.link z.val)) := hf.comp (D.pull_meas β)

theorem History.project_meas :
    Measurable (fun z : D.live β => square (D.link z.val)) :=
  D.read_link β square (square_cont β).measurable

include hm in
theorem History.green_meas :
    Measurable (fun z : D.live β => green (D.link z.val) m) :=
  D.read_link β (fun U => green U m) (green_cont β hm).measurable

include hm in
theorem History.inverse_meas :
    Measurable (fun z : D.live β => (massive (D.link z.val) m)⁻¹) :=
  D.read_link β (fun U => (massive U m)⁻¹) (inverse_cont β hm).measurable

include e in
theorem History.extend {E : Type} [Zero E] [MeasurableSpace E]
    (m : ℝ) (f : Ω → E)
    (h : Measurable (fun z : D.live β => f z.val)) : AEMeasurable f (D.tilt β m) := by
  classical
  refine ⟨_,h.dite (measurable_const (a := (0:E))) (D.live_meas β),
    (D.support β m e).mono ?_⟩
  intro z hz
  dsimp only
  rw [dif_pos (show z ∈ D.live β from hz)]

include hm in
theorem History.observe {E : Type} [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [TopologicalSpace E] [PseudoMetrizableSpace E] [BorelSpace E]
    (u v : Ω → Slot n → ℂ) (hu : Measurable u) (hv : Measurable v)
    (fine : Bool) (φ : Ω → ℝ → ℂ → E)
    (hφ : ∀ (x : D.live β → ℝ) (r : D.live β → ℂ), Measurable x → Measurable r →
      Measurable (fun z => φ z.val (x z) (r z))) (hz : ∀ z x, φ z x 0 = 0) :
    Measurable (fun z : D.live β =>
      ∑ x ∈ (D.grid β z).points, φ z.val x
        (marked (D.link z.val) (D.grid β z) (u z.val) (v z.val) m fine x)) := by
  apply spectral_sum (D.grid β) (D.project_meas β)
    (fun z x P => φ z.val x ((1-(m:ℂ)) * ((u z.val ᵥ* P) ⬝ᵥ
      green (D.link z.val) m *ᵥ dualRow (v z.val)) +
      if fine then (u z.val ᵥ* P) ⬝ᵥ (1:Op n) *ᵥ dualRow (v z.val) else 0))
  · intro x P hx hp
    apply hφ _ _ hx
    have r := row_meas (hu.comp measurable_subtype_coe) hp
    have d := dual_meas (hv.comp (measurable_subtype_coe (p := fun z => z ∈ D.live β)))
    apply (measurable_const.mul (dot_meas r (column_meas (D.green_meas β hm) d))).add
    cases fine
    · exact measurable_const
    · exact dot_meas r (column_meas measurable_const d)
  · intro z x
    simp [Matrix.vecMul_zero,hz]

#print axioms XuGap.Measured.Sea.History.live
#print axioms XuGap.Measured.Sea.History.pull
#print axioms XuGap.Measured.Sea.History.grid
#print axioms XuGap.Measured.Sea.History.live_meas
#print axioms XuGap.Measured.Sea.History.pull_meas
#print axioms XuGap.Measured.Sea.History.read_link
#print axioms XuGap.Measured.Sea.History.project_meas
#print axioms XuGap.Measured.Sea.History.green_meas
#print axioms XuGap.Measured.Sea.History.inverse_meas
#print axioms XuGap.Measured.Sea.History.extend
#print axioms XuGap.Measured.Sea.History.observe

end XuGap.Measured.Sea
