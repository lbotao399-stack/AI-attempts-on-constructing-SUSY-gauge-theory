import SeaFrames.NullCut

/-! Each prescribed entry of an open adjoint walk is nonzero almost everywhere for the actual link law. The result covers any finite path with distinct endpoints. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFrames

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords
variable {n : ℕ} [NeZero n] {x y : Site n}
variable (p : Walk x y) (a : Fin 3)

theorem next_entry (hne : x ≠ y) (b : Fin 3) (U : Config n) :
    entry p a b (gauge (endChange y rotor⁻¹) U) = entry p a (b+1) U := by
  rw [entry, right_change p hne, rotate_entry]
  rfl

theorem first_ae (hne : x ≠ y) : ∀ᵐ U ∂linkMeasure n, entry p a 0 U ≠ 0 := by
  have outside : ∀ᵐ U ∂linkMeasure n, U ∉ cut p a := by
    rw [ae_iff]
    simpa using cut_null p a hne
  have outside' := (product_law (endChange y rotor⁻¹)).quasiMeasurePreserving.ae outside
  filter_upwards [outside,outside'] with U hu hv
  intro h
  have h1 : entry p a 1 U = 0 := by
    by_contra d
    exact hu ⟨h,d⟩
  apply hv
  change entry p a 0 (gauge (endChange y rotor⁻¹) U) = 0 ∧
    entry p a 1 (gauge (endChange y rotor⁻¹) U) ≠ 0
  rw [next_entry p a hne, next_entry p a hne]
  exact ⟨h1,last_nonzero (readPath U p) a h h1⟩

theorem step_ae (hne : x ≠ y) (b : Fin 3)
    (h : ∀ᵐ U ∂linkMeasure n, entry p a b U ≠ 0) :
    ∀ᵐ U ∂linkMeasure n, entry p a (b+1) U ≠ 0 := by
  filter_upwards [(product_law (endChange y rotor⁻¹)).quasiMeasurePreserving.ae h] with U hu
  rwa [← next_entry p a hne]

theorem entry_ae (hne : x ≠ y) (b : Fin 3) : ∀ᵐ U ∂linkMeasure n, entry p a b U ≠ 0 := by
  have h0 := first_ae p a hne
  have h1 := step_ae p a hne 0 h0
  fin_cases b
  · exact h0
  · exact h1
  · exact step_ae p a hne 1 h1

#print axioms XuGap.SeaFrames.next_entry
#print axioms XuGap.SeaFrames.first_ae
#print axioms XuGap.SeaFrames.step_ae
#print axioms XuGap.SeaFrames.entry_ae

end XuGap.SeaFrames
