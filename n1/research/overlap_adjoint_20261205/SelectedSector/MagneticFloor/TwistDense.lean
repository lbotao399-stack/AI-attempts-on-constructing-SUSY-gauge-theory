import SelectedSector.FluxCompact

/-! A test on any dense subset of the real interval suffices.
The resulting cutoff is uniform in the real coupling at fixed
period. Use only the two disk bounds for this step. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy
variable {fam : CouplingFamily} {S : Disk fam} {i k N : ℕ}

theorem two_real_shifts {a b c : ℂ} {r : ℝ}
    (h : ‖a-b‖ < r) (k : ‖c-b‖ < r) : a.re ≤ c.re + 2*r := by
  have e := (le_abs_self _).trans_lt ((Complex.abs_re_le_norm _).trans_lt h)
  have f := (neg_le_abs _).trans_lt ((Complex.abs_re_le_norm _).trans_lt k)
  rw [Complex.sub_re] at e f
  linarith only [e,f]

theorem twist_dense (size : PartitionSize S) {T : Set ℝ} (dense : fam.I ⊆ closure T)
    (onT : ∀ y ∈ T, ∀ r > 0, ∀ᶠ N in atTop, (S.FP i N y).re ≤ (S.F i N y).re + r)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ z ∈ fam.I, (S.FP i N z).re ≤ (S.F i N z).re + ε := by
  refine finite_local_uniform (T:=fam.I) isCompact_Icc ?_
  intro x hx
  have hp : 0 < ε/5 := by positivity
  let U : Set ℝ := {z | ∀ N, ‖S.FP i N z - S.FP i N x‖ < ε/5 ∧ ‖S.F i N z - S.F i N x‖ < ε/5}
  have hv : U ∈ 𝓝 x := flux_uniform_near size i hx hp
  obtain ⟨y,hy,ht⟩ := mem_closure_iff_nhds.mp (dense hx) U hv
  refine ⟨U,mem_nhdsWithin_of_mem_nhds hv,?_⟩
  filter_upwards [onT y ht _ hp] with N hn z hz
  linarith only [two_real_shifts (hz N).1 (hy N).1,hn,
    two_real_shifts (hy N).2 (hz N).2]

theorem twist_from_dense (size : PartitionSize S) {T : Set ℝ} (dense : fam.I ⊆ closure T)
    (onT : ∀ i, ∀ y ∈ T, ∀ r > 0, ∀ᶠ N in atTop, (S.FP i N y).re ≤ (S.F i N y).re + r) :
    TwistBound S := by
  intro i z hz ε he
  filter_upwards [twist_dense size dense (onT i) he] with N h
  simpa only [S.FP_eq i N z hz,S.F_eq i N z hz,Complex.ofReal_re] using h z hz

#print axioms XuGap.SelectedSector.two_real_shifts
#print axioms XuGap.SelectedSector.twist_dense
#print axioms XuGap.SelectedSector.twist_from_dense
end XuGap.SelectedSector
