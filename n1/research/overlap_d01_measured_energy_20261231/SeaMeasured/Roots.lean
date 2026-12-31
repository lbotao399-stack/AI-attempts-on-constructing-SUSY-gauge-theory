import SeaMeasured.Schur

/-! Counts are per common root, and the near count also tests separation. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
variable {ι κ : Type*} (I : Finset ι) (o : ι → κ) (near : ι → ι → Prop)
variable {A B M N : ℝ}
structure Geometry (M N : ℝ) : Prop where
  symmetric : ∀ i ∈ I, ∀ j ∈ I, near i j → near j i
  localCount : ∀ i ∈ I, ((I.filter fun j => o i = o j ∧ near i j).card : ℝ) ≤ M
  totalCount : ∀ i ∈ I, ((I.filter fun j => o i = o j).card : ℝ) ≤ N

def major (A B : ℝ) (i j : ι) :=
  (if o i = o j ∧ near i j then A else 0) + (if o i = o j then B else 0)

theorem major_nn (ha : 0 ≤ A) (hb : 0 ≤ B) (i j : ι) : 0 ≤ major o near A B i j :=
  add_nonneg (ite_nonneg ha le_rfl) (ite_nonneg hb le_rfl)

theorem major_symm (g : Geometry I o near M N) (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) :
    major o near A B i j = major o near A B j i := by
  have p : o i = o j ↔ o j = o i := eq_comm
  have q : near i j ↔ near j i := ⟨g.symmetric i hi j hj,g.symmetric j hj i hi⟩
  simp only [major,p,q]

theorem major_sum (g : Geometry I o near M N) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (i : ι) (hi : i ∈ I) :
    ∑ j ∈ I, major o near A B i j ≤ M * A + N * B := by
  unfold major
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,
    Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (g.localCount i hi) ha)
    (mul_le_mul_of_nonneg_right (g.totalCount i hi) hb)

#print axioms XuGap.SeaMeasured.Geometry
#print axioms XuGap.SeaMeasured.major
#print axioms XuGap.SeaMeasured.major_nn
#print axioms XuGap.SeaMeasured.major_symm
#print axioms XuGap.SeaMeasured.major_sum

end XuGap.SeaMeasured
