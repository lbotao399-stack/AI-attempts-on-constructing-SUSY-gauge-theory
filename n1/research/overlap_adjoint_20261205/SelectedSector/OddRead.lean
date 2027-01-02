import SelectedSector.LatticeLetter

/-! With all twelve adjoint-spin slots per site, an odd number
of independent insertions has zero coefficient even on a singular
configuration. Centering therefore adds no scalar to an odd label. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
open PositiveHistory
variable {r : FixedRegulator} {s : ActualU1ResidualStage}

theorem fieldWord_odd {n k : ℕ} [NeZero n] (U : Config n) (m : ℝ)
    (f : Fin k → Slot n → ℂ) (h : k % 2 = 1) : fieldWord U m k f = 0 := by
  have he := slotCount_eq n
  have h₀ : k ≠ 0 := by omega
  have h₁ : ¬ (k ≤ slotCount n ∧ (slotCount n-k)%2=0) := by omega
  unfold fieldWord orderedWord
  split <;> rfl

theorem Monomial.odd (a : Monomial s.reference) (h : a.fields.length % 2 = 1) :
    read s a = 0 := by
  have he (U : s.reference.gaugeConfig) : integrand s a U = 0 := by
    rw [integrand,fieldWord_odd _ _ _ h,mul_zero,mul_zero]
  simp [read,he]

def Monomial.scale (c : ℂ) (x : Monomial r) : Monomial r := ⟨c • x.factor,x.fields⟩

theorem Monomial.scale_read (x : Monomial s.reference) (c : ℂ) :
    read s (x.scale c) = c * read s x := by
  have he (U : s.reference.gaugeConfig) : integrand s (x.scale c) U = c * integrand s x U := by
    simp only [integrand,scale,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc]
    rfl
  rw [read,read]
  simp_rw [he]
  rw [integral_const_mul,mul_div_assoc]

theorem Insertion.odd_read (a : Insertion s.reference true) (f : SpaceTest) :
    Monomial.read s (a.smear f) = 0 := Monomial.odd _ (a.parity f)

#print axioms XuGap.SelectedSector.fieldWord_odd
#print axioms XuGap.SelectedSector.Monomial.odd
#print axioms XuGap.SelectedSector.Monomial.scale
#print axioms XuGap.SelectedSector.Monomial.scale_read
#print axioms XuGap.SelectedSector.Insertion.odd_read
end XuGap.SelectedSector
