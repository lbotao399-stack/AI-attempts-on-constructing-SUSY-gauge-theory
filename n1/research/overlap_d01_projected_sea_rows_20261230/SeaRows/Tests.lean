import SeaRows.Readout
import SeaRows.Continuity

/-! Every prescribed phase on a fixed finite spectrum is realized by a locally continuous matrix function of energy. The polynomial is frozen while the field varies. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

def LocalTest (U : Config n) (w : ℝ → ℂ) : Prop :=
  ∃ B : Config n → Op n, ContinuousAt B U ∧ ∀ V, Multiplier V (B V) w

theorem constant_test (U : Config n) (a : ℂ) : LocalTest U (fun _ => a) := by
  refine ⟨fun _ => a • 1,continuousAt_const,?_⟩
  intro V c
  rw [mul_smul_comm,mul_one]

theorem test_add {f g : ℝ → ℂ} (hf : LocalTest U f) (hg : LocalTest U g) :
    LocalTest U (fun c => f c + g c) := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨fun V => A V + B V,hA.add hB,?_⟩
  intro V c
  rw [mul_add,hf V c,hg V c,add_smul]

theorem test_mul {f g : ℝ → ℂ} (hf : LocalTest U f) (hg : LocalTest U g) :
    LocalTest U (fun c => f c * g c) := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨fun V => A V * B V,hA.mul hB,?_⟩
  intro V c
  rw [← mul_assoc,hf V c,smul_mul_assoc,hg V c,smul_smul]

include h in
theorem test_factor (a b : ℝ) :
    LocalTest U (fun c => (((c^2 - b^2)/(a^2 - b^2) : ℝ) : ℂ)) := by
  let B := fun V : Config n =>
    (((a^2-b^2:ℝ):ℂ)⁻¹) • (inverseEnergy V - ((b^2:ℝ):ℂ) • (1 : Op n))
  refine ⟨B,continuousAt_const.smul ((energy_at h).sub continuousAt_const),?_⟩
  intro V c
  have e : Commute (heightProjection V c) (inverseEnergy V) :=
    height_commutes (Commute.refl _) _
  dsimp only [B]
  rw [mul_smul_comm,mul_sub,e.eq,height_energy,mul_smul_comm,mul_one,← sub_smul,
    smul_smul,Complex.ofReal_div,Complex.ofReal_sub (c^2),inv_mul_eq_div]

theorem test_sum {s : Finset ℝ} {z : ℝ → ℝ → ℂ} (hz : ∀ a, LocalTest U (z a)) :
    LocalTest U (fun c => ∑ a ∈ s, z a c) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using constant_test U 0
  | @insert a t ha ih => simpa only [Finset.sum_insert ha] using test_add (hz a) ih

theorem test_prod {s : Finset ℝ} {z : ℝ → ℝ → ℂ} (hz : ∀ a, LocalTest U (z a)) :
    LocalTest U (fun c => ∏ a ∈ s, z a c) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using constant_test U 1
  | @insert a t ha ih => simpa only [Finset.prod_insert ha] using test_mul (hz a) ih

#print axioms XuGap.SeaRows.LocalTest
#print axioms XuGap.SeaRows.constant_test
#print axioms XuGap.SeaRows.test_add
#print axioms XuGap.SeaRows.test_mul
#print axioms XuGap.SeaRows.test_factor
#print axioms XuGap.SeaRows.test_sum
#print axioms XuGap.SeaRows.test_prod

end XuGap.SeaRows
