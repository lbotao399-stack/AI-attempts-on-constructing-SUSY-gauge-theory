import D4Bridge.AnnularPositions
import D4Bridge.WickSlots

/-! Apply the same Pauli matrix to the field and test entries of the integration-by-parts identity. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}


variable {I T : Type} [AddCommGroup T] [Module ℂ T] {P₀ : Separated I V}
    {A₀ : SiteData I V} {K : TensorBasis V}

set_option synthInstance.maxHeartbeats 180000

def testPauli (D : Fin 4 → Module.End ℂ T) (i j : Fin 2) : Module.End ℂ T :=
  pauliEntry D i j

theorem scaled_pauli {r : ℕ → ℂ} {L : AnnularPair T V I}
    (Q : Fin 4 → Module.End ℂ V) (D : Fin 4 → Module.End ℂ T)
    (parts : ∀ j, scaledParts r L (Q j) (D j)) (i j : Fin 2) :
    scaledParts r L (pauliEntry Q i j) (testPauli D i j) := by
  intro h v k
  filter_upwards [parts 0 h v k,parts 1 h v k,parts 2 h v k,parts 3 h v k] with n a b c d
  unfold testPauli pauliEntry
  split_ifs <;>
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      mul_add,mul_sub,mul_left_comm (r n) Complex.I,a,b,c,d] <;> ring

theorem wick_axes (i j : Fin 2) :
    testPauli (T := AnnularShape) wickAxis i j = annularD i j := by
  apply LinearMap.ext
  intro h
  apply Subtype.ext
  change _ = wickPartial i j h.val
  unfold testPauli wickPartial pauliEntry
  split_ifs <;> rfl

theorem annular_spin (F : PointMultiplet Z.fields.susy V τ) {s : ℕ → ℝ}
    (d : A₀.positionLaw (fun j => F.vectorEnd (euclidAxis j)))
    (pos : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0)) (y : V) (i j : Fin 2) :
    scaledParts (fun n => (s n : ℂ)) (annularMeasurement A₀ s y) (F.deriv i j)
      (annularD i j) := by
  rw [← real_spin_read F i j, ← wick_axes]
  exact scaled_pauli (T := AnnularShape) (V := V) (I := I)
    (r := fun n => (s n : ℂ)) (L := annularMeasurement A₀ s y)
    (fun j => F.vectorEnd (euclidAxis j)) wickAxis
    (position_parts (A₀ := A₀) (Q := fun j => F.vectorEnd (euclidAxis j)) d pos hs y) i j

#print axioms XuGap.NativeSchwartz.testPauli
#print axioms XuGap.NativeSchwartz.scaled_pauli
#print axioms XuGap.NativeSchwartz.wick_axes
#print axioms XuGap.NativeSchwartz.annular_spin
end XuGap.NativeSchwartz
