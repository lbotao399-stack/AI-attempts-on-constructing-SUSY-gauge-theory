import SeaFrames.OpenPath

/-! Disjoint translates of a positive-mass equator would violate finiteness. A cyclic change accounts for the omitted pole. -/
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

theorem cut_null (hne : x ≠ y) : linkMeasure n (cut p a) = 0 := by
  haveI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  let E := fun i : ℕ => gauge (endChange y (sweep i)) ⁻¹' cut p a
  have em (i : ℕ) : MeasurableSet (E i) :=
    (product_law (endChange y (sweep i))).measurable (cut_meas p a)
  have same (i : ℕ) : linkMeasure n (E i) = linkMeasure n (cut p a) :=
    (product_law _).measure_preimage (cut_meas p a).nullMeasurableSet
  by_contra h
  have e := measure_ne_top (linkMeasure n) (⋃ i, E i)
  apply e
  rw [measure_iUnion (cuts_disjoint p a hne) em]
  change (∑' i, linkMeasure n (E i)) = ⊤
  rw [show (fun i => linkMeasure n (E i)) = (fun _ : ℕ => linkMeasure n (cut p a)) from funext same]
  exact ENNReal.tsum_const_eq_top_of_ne_zero h

theorem rotate_entry (u : SU2) (a j : Fin 3) :
    adjColor (u * rotor⁻¹) a j = adjColor u a (j+1) := by
  apply Complex.ofReal_injective
  change adMatrix (u * rotor⁻¹) a j = adMatrix u a (j+1)
  rw [adjoint_mul, adjoint_inverse, Matrix.mul_apply]
  simp [Matrix.star_apply, rotor_entry, Matrix.one_apply]

theorem last_nonzero (u : SU2) (a : Fin 3)
    (h0 : adjColor u a 0 = 0) (h1 : adjColor u a 1 = 0) : adjColor u a 2 ≠ 0 := by
  intro h2
  have e := congrArg (fun A : Mat3 => A a a) (adjoint_unitaryR u)
  simp [Matrix.mul_apply, Fin.sum_univ_three, adMatrix, h0, h1, h2] at e

#print axioms XuGap.SeaFrames.cut_null
#print axioms XuGap.SeaFrames.rotate_entry
#print axioms XuGap.SeaFrames.last_nonzero

end XuGap.SeaFrames
