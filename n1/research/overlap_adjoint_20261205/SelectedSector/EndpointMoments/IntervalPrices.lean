import SelectedSector.EndpointLaw
import SelectedSector.PrefixCompare

/-! The cutoff order is fixed by the tolerance and the geometry,
before the moments are read. Endpoint prefix prices imply a
uniform relative comparison without any disk bound. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

open LatticeDag.BoundsSplit
variable (fam : CouplingFamily) (i N : ℕ) {ε : ℝ}

def endpointOrder (he : 0 < ε) :=
  Nat.find (cutoff_exists (endpointStep fam i N fam.lo) ((fam.tr fam.lo).size i N) he)

def endpointPrices : Prop :=
  ∀ i, ∀ ε : ℝ, ∀ he : 0 < ε, ∀ᶠ N in atTop, ∀ k ≤ endpointOrder fam i N he,
    (endpointP fam i N).truncated 0 k (endpointStep fam i N fam.lo) ≤
    (1+ε) * (endpointA fam i N).truncated 0 k (endpointStep fam i N fam.lo)

theorem endpoint_twist (price : endpointPrices fam) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, ∀ δ ∈ fam.I, ZP fam δ i N ≤ (1+η) * ZA fam δ i N := by
  let ε := η / (2+η)
  have he : 0 < ε := by unfold ε; positivity
  have hsmall : 0 < 1-ε := sub_pos.mpr (by
    unfold ε
    rw [div_lt_iff₀ (by positivity)]
    linarith)
  have match' : (1-ε)*(1+η) = 1+ε := by
    unfold ε
    field_simp
    ring
  filter_upwards [price i ε he] with N pr δ hδ
  obtain ⟨lo,hi⟩ := endpoint_interval fam i N hδ
  have cut := Nat.find_spec
    (cutoff_exists (endpointStep fam i N fam.lo) ((fam.tr fam.lo).size i N) he)
  have h := (endpointP fam i N).compare_tilts (endpointA fam i N) lo hi
    (by positivity : 0 ≤ 1+ε) cut pr
  rw [endpoint_P,endpoint_A,mul_left_comm (1+η)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  apply le_of_mul_le_mul_left _ hsmall
  rwa [←mul_assoc,match']

variable {fam} (S : Disk fam)

theorem real_in_disk {δ : ℝ} (hδ : δ ∈ fam.I) :
    (δ:ℂ) ∈ Metric.ball (0:ℂ) S.R := by
  rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_lt]
  constructor <;> linarith [S.pos,S.lo,S.hi,hδ.1,hδ.2]

theorem endpoint_uniform (size : PartitionBound S) (price : endpointPrices fam)
    (i : ℕ) (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ δ ∈ fam.I,
      Real.exp (-S.w δ i N) * ZP fam δ i N ≤
        Real.exp (-S.w δ i N) * ZA fam δ i N + ε := by
  obtain ⟨M,hM⟩ := size
  let b := Real.exp (M*S.L i^4)
  have hb : 0 < b := Real.exp_pos _
  have hp := div_pos he hb
  filter_upwards [endpoint_twist fam i price hp] with N pr δ hδ
  have bound := (hM i N _ (real_in_disk S hδ)).1
  rw [S.F_eq i N δ hδ,Complex.norm_real,Real.norm_eq_abs] at bound
  have h := mul_le_mul_of_nonneg_left (pr δ hδ) (Real.exp_pos (-S.w δ i N)).le
  have e := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans bound) hp.le).trans_eq
    (div_mul_cancel₀ ε hb.ne')
  linarith only [e,h]

theorem twist_of_endpoint (size : PartitionBound S) (price : endpointPrices fam) :
    TwistBound S := by
  intro i δ hδ ε he
  exact (endpoint_uniform S size price i he).mono fun _ h => h δ hδ

#print axioms XuGap.SelectedSector.endpointOrder
#print axioms XuGap.SelectedSector.endpointPrices
#print axioms XuGap.SelectedSector.endpoint_twist
#print axioms XuGap.SelectedSector.real_in_disk
#print axioms XuGap.SelectedSector.endpoint_uniform
#print axioms XuGap.SelectedSector.twist_of_endpoint
end XuGap.SelectedSector
