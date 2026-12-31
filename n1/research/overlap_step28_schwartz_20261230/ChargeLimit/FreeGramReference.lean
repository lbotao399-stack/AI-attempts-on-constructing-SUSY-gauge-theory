import ChargeLimit.FreeGramGamma
import ChargeLimit.FreeGramDilation

/-! A single test for all input rows, including all four spin components of γ(F)λ. The normalization here omits the common propagator and color constant. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

open Physical

def reading (g : Test) (v : Spin) : ℂ := form (smear g) (vector v)

lemma reading_real (g : Test) (v : Spin) : (reading g v).im = 0 :=
  (hermitian _).im_star_dotProduct_mulVec_self _

theorem signal (hg : Near g (1/24)) {r : ℝ} (hr : 0 < r) (v : Spin) :
    24 * r * Minor.energy v ≤ (reading (dilate r g) v).re := by
  have h := coercive hg hr (vector v)
  rw [vector_energy,← mul_assoc,mul_comm r] at h
  exact h

theorem component (hg : Near g (1/24)) {r : ℝ} (hr : 0 < r) (α : Fin 4) :
    24 * r ≤ ‖reading (dilate r g) (unitSpin α)‖ := by
  simpa only [unit_energy,mul_one] using
    (signal hg hr (unitSpin α)).trans (Complex.re_le_norm _)

open scoped ComplexOrder in
theorem reference :
    ∃ g : Test, Free.Probe g ∧ (∫ x, g x) = 1 ∧
      ∀ r : ℝ, 0 < r → Free.Probe (dilate r g) ∧ (smear (dilate r g)).PosDef ∧
        0 < (smear (dilate r g)).det ∧
        (∀ u, r * Minor.energy u ≤ (form (smear (dilate r g)) u).re) ∧
        (∀ v, 24 * r * Minor.energy v ≤ (reading (dilate r g) v).re) ∧
        ∀ α, 24 * r ≤ ‖reading (dilate r g) (unitSpin α)‖ := by
  obtain ⟨f,hf⟩ := near (show (0:ℝ) < 1/24 by norm_num)
  exact ⟨f,hf.toProbe,hf.mass,fun r hr =>
    ⟨dilation hf.toProbe hr,gram_theorem hf hr,(gram_theorem hf hr).det_pos,
      coercive hf hr,signal hf hr,component hf hr⟩⟩

end ChargeLimit.FreeGram
