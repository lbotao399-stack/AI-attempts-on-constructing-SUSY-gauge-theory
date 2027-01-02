import SelectedSector.PlaquetteTilt

/-! Only the right endpoint supplies coefficients. The period and
the lattice spacing fix the lattice size at every point, and the
bare coupling comparison comes from the original family. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

open LatticeDag.BoundsSplit
variable (fam : CouplingFamily) (i N : ℕ)

def endpointA : PlaquetteLaw ((fam.tr fam.lo).size i N) :=
  ordinaryLaw ((fam.tr fam.lo).lattice i N) ((fam.tr fam.hi).β i N)
    ((fam.tr fam.hi).β_nonneg i N)

def endpointP : PlaquetteLaw ((fam.tr fam.lo).size i N) :=
  periodicLaw ((fam.tr fam.lo).lattice i N) ((fam.tr fam.hi).β i N)

def endpointStep (δ : ℝ) :=
  (fam.tr fam.hi).β i N - (fam.tr δ).β i N

theorem endpoint_interval {δ : ℝ} (hδ : δ ∈ fam.I) :
    endpointStep fam i N δ ∈ Icc 0 (endpointStep fam i N fam.lo) := by
  obtain ⟨c,hc,C,h⟩ := fam.rate
  have low := (h i N fam.lo ⟨le_rfl,fam.lt.le⟩ δ hδ hδ.1).1
  have high := (h i N δ hδ fam.hi ⟨fam.lt.le,le_rfl⟩ hδ.2).1
  exact ⟨(mul_nonneg hc.le (sub_nonneg.mpr hδ.2)).trans high,
    sub_le_sub_left (sub_nonneg.mp ((mul_nonneg hc.le
      (sub_nonneg.mpr hδ.1)).trans low)) _⟩

theorem denominator_same {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) (β : ℝ) :
    denominator (n:=a) β 0 = denominator (n:=b) β 0 := by
  subst h
  rfl

theorem flux_same {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) (β : ℝ) :
    Magnetic.vacuum a β 0 = Magnetic.vacuum b β 0 := by
  subst h
  rfl

def wilsonConstant (δ : ℝ) :=
  Real.exp (-endpointStep fam i N δ * (6*((fam.tr fam.lo).size i N:ℝ)^4))

theorem endpoint_A (δ : ℝ) :
    ZA fam δ i N = wilsonConstant fam i N δ *
      (endpointA fam i N).realTilt (endpointStep fam i N δ) := by
  rw [(ZA_eq fam δ i N).2,denominator_same (size_common fam δ fam.lo i N)]
  have e := ordinary_tilt_real ((fam.tr fam.lo).lattice i N)
    ((fam.tr fam.hi).β_nonneg i N) (endpointStep fam i N δ)
  unfold endpointStep at e
  rw [sub_sub_cancel] at e
  exact e

theorem endpoint_P (δ : ℝ) :
    ZP fam δ i N = wilsonConstant fam i N δ *
      (endpointP fam i N).realTilt (endpointStep fam i N δ) := by
  rw [ZP,flux_same (size_common fam δ fam.lo i N)]
  have e := periodic_tilt_real ((fam.tr fam.lo).lattice i N)
    ((fam.tr fam.hi).β i N) (endpointStep fam i N δ)
  unfold endpointStep at e
  rw [sub_sub_cancel] at e
  exact e

theorem endpoint_A_zero :
    (endpointA fam i N).moment 0 = ZA fam fam.hi i N := by
  rw [endpoint_A]
  simp only [wilsonConstant,endpointStep,sub_self,neg_zero,zero_mul,Real.exp_zero,one_mul,
    PlaquetteLaw.tilt_zero]

theorem endpoint_P_zero :
    (endpointP fam i N).moment 0 = ZP fam fam.hi i N := by
  rw [endpoint_P]
  simp only [wilsonConstant,endpointStep,sub_self,neg_zero,zero_mul,Real.exp_zero,one_mul,
    PlaquetteLaw.tilt_zero]

#print axioms XuGap.SelectedSector.endpointA
#print axioms XuGap.SelectedSector.endpointP
#print axioms XuGap.SelectedSector.endpointStep
#print axioms XuGap.SelectedSector.endpoint_interval
#print axioms XuGap.SelectedSector.denominator_same
#print axioms XuGap.SelectedSector.flux_same
#print axioms XuGap.SelectedSector.wilsonConstant
#print axioms XuGap.SelectedSector.endpoint_A
#print axioms XuGap.SelectedSector.endpoint_P
#print axioms XuGap.SelectedSector.endpoint_A_zero
#print axioms XuGap.SelectedSector.endpoint_P_zero
end XuGap.SelectedSector
