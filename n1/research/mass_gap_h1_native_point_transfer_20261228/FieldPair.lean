import D4Bridge.PhysicalRead
import D4Bridge.RawPair

/-!
# A local pair from a continuum point field

The growth constant and order are selected once for the field. The
two original actions are the field at the rescaled test and its given
formal adjoint on the same domain. No choices of bounded extensions
enter these two projections.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}

    {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι) (e : ℕ → ℝ)

def FifthBound (A : PointForm S.resolution.pieces) : Prop :=
  ∃ e₀ C : ℝ, 0 < e₀ ∧ ∀ E, 0 < E → E ≤ e₀ → ‖originOp A E‖ ≤ C * E^5

theorem FifthBound.growth {A : PointForm S.resolution.pieces} (ha : FifthBound A) :
    ∃ B n, FieldGrowth (originOp A) 5 B n := by
  obtain ⟨ε,C,hε,h⟩ := ha
  exact origin_growth A hε h

variable (U : Ultrafilter ℕ) (he : ∀ i, 0 < e i) (hu : ∀ i, e i ≤ 1)
    (ha : FifthBound (X.fields.form a))
variable {η : ℝ} {f : SpaceTest} (hf : LocalTest η f)

def physicalPair (he : ∀ i, 0 < e i) (hu : ∀ i, e i ≤ 1)
    (ha : FifthBound (X.fields.form a)) (hf : LocalTest η f) :
    OriginalLocalPair S e (fun i => (he i).le) :=
  realizedPair S e (fifthArray S e (X.fields.form a)) f
    (fun i => (X.fields.smear a (fifthTest (he i) f)).act) he
    (fifth_raw S e (X.fields.form a) he hu ha.growth.choose_spec.choose_spec)
    (fun i => (X.fields.smear a (fifthTest (he i) f)).back)
    (fun i => (X.fields.smear a (fifthTest (he i) f)).formal)
    (physical_identifies X a e he hf)

theorem physical_actions (i : ℕ) :
    (physicalPair X a e he hu ha hf).F i = (X.fields.smear a (fifthTest (he i) f)).act ∧
    (physicalPair X a e he hu ha hf).G i = (X.fields.smear a (fifthTest (he i) f)).back :=
  ⟨rfl,rfl⟩

include he in
theorem fifth_norm (i : ℕ) :
    ‖fifthArray S e (X.fields.form a) 1 1 i‖ = ‖originOp (X.fields.form a) (e i)‖ / (e i)^5 := by
  rw [fifth_square,_root_.norm_smul (↑((e i)⁻¹ ^ 5) : ℂ) (originOp (X.fields.form a) (e i)),Complex.norm_real,Real.norm_of_nonneg (by have := he i; positivity),
    inv_pow,div_eq_mul_inv,mul_comm]

#print axioms XuGap.NativeSchwartz.FifthBound
#print axioms XuGap.NativeSchwartz.FifthBound.growth
#print axioms XuGap.NativeSchwartz.physicalPair
#print axioms XuGap.NativeSchwartz.physical_actions
#print axioms XuGap.NativeSchwartz.fifth_norm
end XuGap.NativeSchwartz
